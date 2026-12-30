"""Checked map/reduce fragment. Python's parser only provides expression trees.
No input program is passed to eval, exec, or the Python bytecode compiler."""
import ast,re
def need(p,code,why):
    if not p:raise ValueError(code+' — '+why)
def bare(source):
    # Every accepted form is a bounded pass over its input or a closed formula, so it always halts.
    return re.sub(r'^(halt|mayhalt) +(?=def\b)','',source,flags=re.M)
def symbol(x):return x.id if isinstance(x,ast.Name) else None
def same(tree,text):
    return ast.dump(tree)==ast.dump(ast.parse(text,mode='eval').body)
def header(f,annotation):
    need(isinstance(f,ast.FunctionDef) and len(f.args.args)==1 and not
         (f.decorator_list or f.args.posonlyargs or f.args.kwonlyargs or f.args.vararg or
          f.args.kwarg or f.args.defaults or getattr(f,'type_params',None)) and symbol(f.returns)=='int',
         'SignatureError','Expected one typed list parameter and a plain int result.')
    p=f.args.args[0]
    need(p.annotation and same(p.annotation,annotation),'SignatureError','Expected '+annotation)
    return p.arg
def binding(stmt):
    need(isinstance(stmt,ast.Assign) and len(stmt.targets)==1 and symbol(stmt.targets[0]),
         'BindingError','Expected an immutable let binding.')
    return symbol(stmt.targets[0])
def operand(e):
    negative=absolute=False
    while True:
        if isinstance(e,ast.UnaryOp) and type(e.op)==ast.USub:
            if not absolute: negative=not negative
            e=e.operand
        elif isinstance(e,ast.Call) and symbol(e.func)=='abs' and len(e.args)==1 and not e.keywords:
            absolute=True;e=e.args[0]
        else:break
    return symbol(e),absolute,negative
def compile_source(source):
    need(source.isascii(),'ParseError','Expected ASCII Raptor source.')
    source=bare(source)
    lines=source.splitlines()
    stripped=[re.sub(r'^(\s*)let[ \t]+',r'\1',s) for s in lines]
    try:mod=ast.parse('\n'.join(stripped))
    except (SyntaxError,RecursionError) as e:raise ValueError('ParseError — invalid source') from e
    need(len(mod.body)==2,'ComplexityProofError','Expected one balanced reduction and one map.')
    f,g=mod.body
    items=header(f,'list[int]');rows=header(g,'list[(int,int)]')
    need(f.name!=g.name and len(f.body)==4 and len(g.body)==2,'ComplexityProofError','Unrecognized call graph or work.')
    for i,test in enumerate(f.body[:2]):
        need(isinstance(test,ast.If) and not test.orelse and same(test.test,f'len({items}) == {i}') and
             len(test.body)==1 and isinstance(test.body[0],ast.Return) and test.body[0].value and
             same(test.body[0].value, '0' if i==0 else items+'[0]'),
             'BaseCaseError','Define the empty sum and singleton result before splitting.')
    m=binding(f.body[2]);charges=binding(g.body[0])
    for st in (f.body[2],g.body[0]):
        need(st.col_offset==4 and lines[st.lineno-1].strip().startswith('let '),'BindingError','Use let for local bindings.')
    need(same(f.body[2].value,f'len({items}) / 2'),'TerminationError','Split at half the remaining length.')
    rec=f'{f.name}({items}[:{m}]) + {f.name}({items}[{m}:])'
    need(isinstance(f.body[-1],ast.Return) and f.body[-1].value and same(f.body[-1].value,rec),
         'TerminationError','Recursive calls must cover complementary strictly shorter slices.')
    comp=g.body[0].value
    need(isinstance(comp,ast.ListComp) and len(comp.generators)==1 and isinstance(comp.elt,ast.BinOp)
         and isinstance(comp.elt.op,ast.Mult),'ComplexityProofError','Expected one product per input pair.')
    gen=comp.generators[0]
    need(symbol(gen.iter)==rows and not gen.ifs and not gen.is_async and isinstance(gen.target,ast.Tuple)
         and len(gen.target.elts)==2,'ComplexityProofError','Expected an unconditional map over pairs.')
    x,y=map(symbol,gen.target.elts)
    names=[x,y,f.name,g.name,items,m,rows,charges]
    need(all(names) and len(set(names))==len(names) and not set(names)&{'int','list','abs','len'},
         'BindingError','This preview requires distinct, unshadowed identifiers.')
    a,aa,an=operand(comp.elt.left);b,ba,bn=operand(comp.elt.right)
    need({a,b}=={x,y},'CapacityError','Use each field exactly once, optionally applying abs or unary minus.')
    need(isinstance(g.body[1],ast.Return) and g.body[1].value and same(g.body[1].value,f'{f.name}({charges})'),
         'ComplexityProofError','Return the checked reduction over the allocated array.')
    return dict(entry=g.name,reducer=f.name,reverse=int(a==y),signMode=int(aa)+2*int(ba)+4*int(an!=bn),
                rows='one product per input pair',split='floor(n/2), ceil(n/2)',termination='n >= 2 implies both child lengths are positive and strictly less than n')
