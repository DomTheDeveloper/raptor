"""Pure Raptor row reductions. The polynomial optimizer proposes, Lean checks."""
import ast,re,hashlib
from functools import lru_cache
from collections import Counter
from frontend import header,need,symbol,binding
ONE=(0,0)
X={(1,0):1}
Y={(0,1):1}

def const(x):return {ONE:x} if x else {}
def trim(d):return {k:v for k,v in d.items() if v}
def add(a,b,m=1):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,0)+m*v
    return trim(c)
def mul(a,b):
    c=Counter()
    for (x,y),u in a.items():
        for (i,j),v in b.items():c[x+i,y+j]+=u*v
    return trim(c)

def divide(f,g):
    """Exact division in Z[q,p]. Prove nonzero even when f is dead."""
    need(g,'DivisionByZeroError','The denominator is identically zero.')
    z=g.get(ONE,0)
    need(z and all(k in [ONE,(2,0),(0,2)] and c*z>0 for k,c in g.items()),
        'NonZeroProofError','Denominator may vanish or lacks a strict sign proof.')
    q={}
    while f:
        a,b=max(f),max(g)
        need(all(i>=j for i,j in zip(a,b)) and f[a]%g[b]==0,
             'ExactDivisionProofError','An exact integer quotient is required.')
        m={(a[0]-b[0],a[1]-b[1]):f[a]//g[b]}
        q=add(q,m)
        f=add(f,mul(m,g),-1)
    return q

def tree_nodes(t):
    if type(t)!=tuple:return {t}
    return {t}|tree_nodes(t[1])|tree_nodes(t[2])
def complexity(t):
    nodes=[x for x in tree_nodes(t) if type(x)==tuple]
    return (sum(3 if x[0]=='*' else 1 for x in nodes),len(nodes),len(str(t)),str(t))

@lru_cache(maxsize=4096)
def choose(terms):
    """Search both variable orders at every Horner step, then score the DAG."""
    if not terms:return 0
    p=dict(terms)
    if set(p)=={ONE}:return p[ONE]
    cand=[]
    for i,var in enumerate(['q','p']):
        if not any(k[i] for k in p):continue
        div={};rest={}
        for (x,y),v in p.items():
            if (x,y)[i]:div[x-(i==0),y-(i==1)]=v
            else:rest[x,y]=v
        a=select(div);b=select(rest)
        unit=var if a==1 else ('-',0,var) if a==-1 else ('*',var,a)
        if b==0:r=unit
        elif type(b)==int and b<0:r=('-',unit,-b)
        elif a==-1:r=('-',b,var)
        else:r=('+',unit,b)
        cand.append(r)
    return min(cand,key=complexity)
def select(p):return choose(tuple(sorted(p.items())))
def render(t,kind='plain',bound=False):
    if type(t)==str:
        if kind=='lean':return ('Q' if t=='q' else 'P') if bound else ('r.1' if t=='q' else 'r.2')
        return t.upper() if bound else t
    if type(t)==int:
        if bound:return str(abs(t))
        return f'({t} : Int)' if kind=='lean' else str(t)
    op,a,b=t
    if bound and op=='-':op='+'
    return f'({render(a,kind,bound)} {op} {render(b,kind,bound)})'

def unary_call(x,k):
    return isinstance(x,ast.Call) and symbol(x.func)==k and len(x.args)==1 and not x.keywords
def opof(x):
    return {ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/'}.get(type(x.op))
def parse(source):
    need(source.isascii(),'ParseError','Only ASCII source is accepted.')
    lines=source.splitlines()
    try:mod=ast.parse('\n'.join(re.sub(r'^(\s*)let[ \t]+',r'\1',s) for s in lines))
    except (RecursionError,SyntaxError,ValueError) as e:raise ValueError('ParseError — malformed Raptor module') from e
    need(len(mod.body)==1,'FragmentError','One typed function per file is required.')
    f=mod.body[0]
    rows=header(f,'list[(int,int)]')
    reserved={'range','sum','len','int','list'}
    need(len(f.body)>=2 and isinstance(f.body[-1],ast.Return) and rows!=f.name and
         not reserved.intersection({rows,f.name}),'FragmentError','Expected immutable maps then a sum expression.')
    arrays={};maps=[];divs=[];stats=Counter()
    for stmt in f.body[:-1]:
        name=binding(stmt)
        need(stmt.col_offset==4 and lines[stmt.lineno-1].strip().startswith('let ') and
             name not in arrays and name not in reserved|{f.name,rows},'BindingError','Use distinct immutable let names.')
        c=stmt.value
        need(isinstance(c,ast.ListComp) and len(c.generators)==1,'FragmentError','Expected one map per binding.')
        g=c.generators[0]
        need(not g.ifs and not g.is_async,'EffectError','Cannot fuse a filtered or asynchronous map.')
        indexed=unary_call(g.iter,'range')
        ban=set(arrays)|reserved|{name,rows,f.name}
        if indexed:
            a=g.iter.args[0];idx=symbol(g.target)
            need(idx and idx not in ban and unary_call(a,'len') and symbol(a.args[0])==rows,
                 'IndexProofError','The loop must cover range(len(rows)) exactly.')
            env={}
        else:
            need(isinstance(g.target,ast.Tuple) and len(g.target.elts)==2 and symbol(g.iter)==rows,
                 'FragmentError','Map over the pair input directly.')
            x,y=map(symbol,g.target.elts)
            need(x and y and x!=y and not {x,y}&ban,'BindingError','Expected fresh pair names.')
            env={x:('r.1','r.1',X),y:('r.2','r.2',Y)}
        refs=set()
        def walk(e):
            if symbol(e) in env:return env[symbol(e)]
            if isinstance(e,ast.Constant) and type(e.value)==int:
                u=f'({e.value} : Int)'
                return u,u,const(e.value)
            if indexed and isinstance(e,ast.Subscript):
                ref=symbol(e.value)
                need(ref in arrays and symbol(e.slice)==idx,'IndexProofError',
                     'An aligned read must use the current index of a previous array.')
                j=arrays[ref];refs.add(j);stats['indexed_reads']+=1
                return f'(atI (a{j} xs) i)',maps[j]['row'],maps[j]['poly']
            if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.USub):
                u,v,p=walk(e.operand);stats['sub']+=1
                return f'(-{u})',f'(-{v})',mul(p,const(-1))
            need(isinstance(e,ast.BinOp) and opof(e),'ExpressionError','Only integer arithmetic and aligned row reads are pure here.')
            a,b,p=walk(e.left);x,y,q=walk(e.right);op=opof(e)
            stats[{'+':'add','-':'sub','*':'mul','/':'div'}[op]]+=1
            if op=='/':
                poly=divide(p,q);divs.append((b,y,poly,q))
            else:poly=mul(p,q) if op=='*' else add(p,q,1 if op=='+' else -1)
            return f'({a} {op} {x})',f'({b} {op} {y})',poly
        orig,row,poly=walk(c.elt)
        arrays[name]=len(maps)
        maps.append(dict(name=name,orig=orig,row=row,poly=poly,refs=sorted(refs),indexed=indexed))
    used=set()
    def final(e):
        if unary_call(e,'sum') and symbol(e.args[0]) in arrays:
            j=arrays[symbol(e.args[0])];used.add(j);stats['reductions']+=1
            return f'(a{j} xs).sum',maps[j]['row'],maps[j]['poly']
        if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.USub):
            a,b,p=final(e.operand);return f'(-{a})',f'(-{b})',mul(p,const(-1))
        if isinstance(e,ast.BinOp) and opof(e) in ['+','-']:
            a,b,p=final(e.left);x,y,q=final(e.right);op=opof(e)
            return f'({a} {op} {x})',f'({b} {op} {y})',add(p,q,1 if op=='+' else -1)
        if isinstance(e,ast.BinOp) and opof(e)=='*':
            for lit,other in [(e.left,e.right),(e.right,e.left)]:
                if isinstance(lit,ast.Constant) and type(lit.value)==int:
                    a,b,p=final(other);k=lit.value
                    return f'(({k} : Int) * {a})',f'(({k} : Int) * {b})',mul(p,const(k))
        raise ValueError('ReductionError — return a linear combination of array sums.')
    original,point,poly=final(f.body[-1].value)
    return dict(name=f.name,original=original,point=point,maps=maps,divs=divs,
                stats=dict(stats),used=sorted(used),tree=select(poly),poly=poly)

def program(source):
    # Reuse the earlier termination and slice coverage checks without trusting
    # source names. Its compressed sign descriptor is sufficient here only for
    # the unsigned syntax with no abs or extra unary operators.
    from frontend import bare,compile_source
    source=bare(source)
    if len(re.findall(r'^def\s+',source,re.M))==2:
        descriptor=compile_source(source)
        need(descriptor['signMode']==0 and not re.search(r'\babs\b',source),
             'FragmentError','Use the previous backend for absolute values.')
        tail=source[source.index('\ndef ',source.index('def ')+1)+1:]
        tail=re.sub(r'return\s+'+re.escape(descriptor['reducer'])+r'\s*\(', 'return sum(',tail)
        need(descriptor['reducer'] not in {'sum','range'},'BindingError','Shadowed reduction.')
        v=parse(tail)
        v['balanced']=True
    else:v=parse(source)
    return v

def ordered(t):
    order=[]
    def visit(x):
        if x in order:return
        if type(x)==tuple:visit(x[1]);visit(x[2])
        order.append(x)
    visit(t)
    return order

def proof(v):
    t=v['tree'];result=render(t,'lean')
    code=['import Kernel','open Kernel','set_option maxHeartbeats 2000000',
          'set_option linter.unusedVariables false']
    def emit(*items):code.extend(items)
    claims=[]
    for j,m in enumerate(v['maps']):
        if m['indexed']:
            body='aligned xs (fun i => '+m['orig']+')'
        else:body='xs.map (fun r => '+m['orig']+')'
        emit(f'def f{j} (r : Row) : Int := '+m['row'],
             f'def a{j} (xs : List Row) : List Int := '+body,
             f'theorem m{j} (xs : List Row) : a{j} xs = xs.map f{j} := by')
        if not m['indexed']:emit('  rfl')
        else:
            emit(f'  unfold a{j}','  apply align','  intro i r h')
            if m['refs']:
                steps=', '.join(f'm{k} xs, Kernel.read f{k} h' for k in m['refs'])
                emit('  rw ['+steps+'] <;> rfl')
            else:emit('  rfl')
        claims.append('m'+str(j))
        for k in m['refs']:
            claim=f'index{j}_{k}'
            emit(f'theorem {claim} (xs : List Row) (i : Nat) (h : i ∈ List.range xs.length) :',
                 f'    ∃ r, xs[i]? = some r ∧ (a{k} xs)[i]? = some (f{k} r) := by',
                 f'  rw [m{k}]','  exact mapped_valid _ h')
            claims.append(claim)
    def earlier(j):
        return [f'  have eq{k} := quotient{k} r' for k in range(j)]
    for j,(a,b,p,g) in enumerate(v['divs']):
        qt=render(select(p),'lean')
        canonical=f"({g[ONE]} : Int)"+''.join(f' + ({g[k]}) * (r.{col} * r.{col})' for col,k in [(1,(2,0)),(2,(0,2))] if k in g)
        emit(f'theorem nonzero{j} (r : Row) : {b} ≠ 0 := by',*earlier(j),
             f'  have eq : {b} = {canonical} := by grind',
             '  have sqQ := Kernel.sq r.1','  have sqP := Kernel.sq r.2',
             '  rw [eq]','  omega',
             f'theorem quotient{j} (r : Row) : ({a} / {b}) = {qt} := by',*earlier(j),
             f'  have eq : {a} = {qt} * {b} := by grind',
             f'  exact (congrArg (fun z : Int => z / {b}) eq).trans (Int.mul_ediv_cancel _ (nonzero{j} r))')
        claims.extend([f'nonzero{j}',f'quotient{j}'])
    emit(f'def term (r : Row) : Int := {result}',
         f'theorem point (r : Row) : {v["point"]} = term r := by',
         '  unfold term',*earlier(len(v['divs'])),'  grind')
    src='splitSum (a0 xs)' if v.get('balanced') else v['original']
    emit(f'def source (xs : List Row) : Int := {src}',
         'def fused (xs : List Row) := xs.foldl (fun s r => s + term r) (0:Int)',
         'theorem fold_ok (xs : List Row) : source xs = fused xs := by',
         '  unfold source fused','  rw ['+(', '.join((['split_correct'] if v.get('balanced') else [])+
                        [f'm{j} xs' for j in v['used']]+['stream']))+']',
         '  induction xs with','  | nil => simp','  | cons r rs ih =>',
         '    simp only [List.map_cons, List.sum_cons]',
         '    have h := point r',
         '    simp only ['+', '.join(f'f{j}' for j in v['used'])+'] at *',
         '    grind')
    if type(t)==int:
        emit(f'def target (xs : List Row) := Int.ofNat xs.length * {result}',
             'theorem optimized (xs : List Row) : source xs = target xs := by',
             '  rw [fold_ok, fused, stream]',
             f'  exact Kernel.constantFold xs {result}')
    else:emit('theorem optimized (xs : List Row) : source xs = fused xs := fold_ok xs')
    claims+=['point','optimized']
    order=ordered(t);nc=len(order);M=render(t,'lean',True)
    bounds=[render(x,'lean',True) for x in order]
    peak=f'({M} * n)'
    for b in bounds:peak=f'(max {b} {peak})'
    emit(f'def peak (Q P n : Nat) := {peak}',
         'theorem components (r : Row) (Q P : Nat) (x : r.1.natAbs ≤ Q) (y : r.2.natAbs ≤ P) :')
    claim=[f'({render(x,"lean")}).natAbs ≤ {b}' for x,b in zip(order,bounds)]
    emit('    '+' ∧ '.join('('+c+')' for c in claim)+' := by')
    for i,x in enumerate(order):
        if type(x)==int:step='by decide'
        elif type(x)==str:step='x' if x=='q' else 'y'
        else:
            op,a,b=x
            step='Kernel.'+{'+':'ba','-':'bs','*':'bm'}[op]+f' z{order.index(a)} z{order.index(b)}'
        emit(f'  have z{i} : {claim[i]} := {step}')
    emit('  exact '+('⟨'+', '.join('z'+str(i) for i in range(nc))+'⟩' if nc>1 else 'z0'))
    hx='(data : ∀ r ∈ xs, r.1.natAbs ≤ Q ∧ r.2.natAbs ≤ P)'
    emit('theorem safe (xs : List Row) (Q P w : Nat)', '    '+hx,
         '    (fits : peak Q P xs.length < 2^w) :',
         '    (∀ r ∈ xs, '+' ∧ '.join(f'(({render(x,"lean")}).natAbs < 2^w)' for x in order)+') ∧',
         '    (∀ k, ((xs.take k).foldl (fun s r => s + term r) (0:Int)).natAbs < 2^w) := by',
         '  simp only [peak, Nat.max_lt] at fits',
         '  constructor','  · intro r h',
         '    have C := components r Q P (data r h).1 (data r h).2')
    def get(q,n,j):return q+'.2'*j+('.1' if j+1<n else '')
    terms=[f'Nat.lt_of_le_of_lt {get("C",nc,i)} {get("fits",nc+1,nc-1-i)}' for i in range(nc)]
    emit('    exact '+('⟨'+', '.join(terms)+'⟩' if nc>1 else terms[0]),
         f'  · apply Kernel.prefixes xs term {M} _ _ {get("fits",nc+1,nc)}',
         '    intro r h','    have C := components r Q P (data r h).1 (data r h).2',
         '    exact '+get('C',nc,nc-1))
    claims+=['components','safe']
    import admission
    extra,checks=admission.theorem(t)
    emit(*extra)
    claims+=checks
    for claim in claims:emit('#print axioms '+claim)
    return '\n'.join(code)+'\n'
