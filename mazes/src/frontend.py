"""Raptor bounded graph front end. No submitted Python or JS is run."""
import ast as A
from collections import deque
from functools import lru_cache
from hashlib import sha256
import re

CANONICAL_OPS = ['mark_source','enqueue_source','while_nonempty','pop_front','stop_on_goal',
                 'follow_parents','reverse_path','return_path','scan_neighbors_in_order',
                 'if_unseen','mark_parent','push_back','return_empty_on_exhaustion']

RESERVED = set("""u8 u16 u32 i8 i16 i32 deque list reversed len Graph Path finite open var
    let unsafe asm print error range match ok err Result pass forever loop bits sbits minint
    compact service int parse_int read_byte min max wrap_add wrap_sub wrap_mul sat_add
    sat_sub sat_mul true""".split())

def need(ok, msg, at=None):
    if not ok:
        raise ValueError(f"line {getattr(at, 'lineno', 1)}: {msg}")

def var(node):
    need(isinstance(node, A.Name), "expected an unaliased name", node)
    return node.id

def number(node):
    need(isinstance(node, A.Constant) and type(node.value) is int, "expected an integer literal", node)
    return node.value

@lru_cache(512)
def pattern(s):
    return A.dump(A.parse(s).body[0])

def matches(node, *choices):
    """Compare full ASTs, including keyword arguments and all effectful children."""
    if isinstance(node,A.expr):
        node = A.Expr(value=node)
    tree = A.dump(node)
    return any(tree == pattern(s) for s in choices)

def assign_name(stmt):
    need(isinstance(stmt,A.Assign) and len(stmt.targets)==1,"expected a single assignment",stmt)
    return var(stmt.targets[0])

def parse(src):
    need(isinstance(src,str) and src.isascii() and 0<len(src)<=16384 and len(src.splitlines())<=256,
         "expected ASCII source up to 16 KiB and 256 lines")
    src=src.replace('\r\n','\n')
    need(all(ord(c)>=32 or c=='\n' for c in src),"invalid source character")
    src,n=re.subn(r'(?m)^finite +def +','def ',src,count=1)
    need(n==1,"expected a finite graph function")
    try:
        top = A.parse(src)
    except (ValueError,SyntaxError,RecursionError) as exc:
        raise ValueError("invalid source syntax") from exc
    need(len(top.body)==1 and isinstance(top.body[0],A.FunctionDef),"expected one graph function")
    fn=top.body[0]
    need(sum(1 for _ in A.walk(fn))<=512,"graph expression budget exceeded")
    args=fn.args
    need(not (fn.decorator_list or getattr(fn,'type_params',[]) or args.defaults or args.kw_defaults
          or args.posonlyargs or args.kwonlyargs or args.vararg or args.kwarg) and len(args.args)==3,
          "expected graph, source and destination parameters only",fn)
    graph,source,goal=args.args
    typ=graph.annotation
    need(isinstance(typ,A.Subscript) and var(typ.value)=='Graph'
         and isinstance(typ.slice,A.Tuple) and len(typ.slice.elts)==2,
         "expected Graph[capacity, degree]",fn)
    c,d=map(number,typ.slice.elts)
    need(1<=c<=255 and 1<=d<=8,"invalid graph bounds",fn)
    need(var(source.annotation)==var(goal.annotation)=='u8' and fn.returns is not None
         and matches(fn.returns,f'Path[{c}]'),"expected u8 endpoints and matching Path capacity",fn)
    return fn,c,d

def recover(src):
    fn,c,d=parse(src)
    g,s,t=(a.arg for a in fn.args.args)
    used=set()
    roles={}
    def bind(role,name,at):
        need(name not in used and name not in RESERVED and len(name)<=64,
             f"shadowed, reserved or overlong name {name}",at)
        used.add(name)
        roles[role]=name
        return name
    for role,name in [('function',fn.name),('graph',g),('source',s),('goal',t)]:bind(role,name,fn)
    need(4<=len(fn.body)<=6 and matches(fn.body[-1],'return []'),"expected initialization, loop, empty path return",fn)
    init=fn.body[:-2]
    loop=fn.body[-2]
    p=q=None
    i=0
    while i<len(init):
        stmt=init[i]
        v=assign_name(stmt)
        expr=stmt.value
        i+=1
        if isinstance(expr,A.Dict):
            need(p is None,"duplicate predecessor map",stmt)
            p=bind('parent',v,stmt)
            if not expr.keys:
                need(i<len(init) and matches(init[i],f'{p}[{s}] = {s}'),"source must be marked",stmt)
                i+=1
            else:
                need(matches(expr,f'{{{s}:{s}}}'),"only the source can be marked initially",stmt)
        else:
            need(q is None,"duplicate FIFO",stmt)
            q=bind('queue',v,stmt)
            if matches(expr,'deque()','deque([])'):
                need(i<len(init) and matches(init[i],f'{q}.append({s})'),"enqueue only the source",stmt)
                i+=1
            else:
                need(matches(expr,f'deque([{s}])'),"expected a fresh FIFO with the source",stmt)
    need(p and q,"expected distinct queue and predecessor map",fn)
    need(isinstance(loop,A.While) and not loop.orelse and len(loop.body)==3 and
         matches(loop.test,q,f'len({q}) > 0',f'len({q}) != 0',f'len({q})'),
         "expected a FIFO drain loop",loop)
    pop,stop,visit=loop.body
    u=bind('current',assign_name(pop),pop)
    need(matches(pop.value,f'{q}.popleft()'),"remove from the front of the FIFO",pop)
    need(isinstance(stop,A.If) and not stop.orelse and matches(stop.test,f'{u} == {t}',f'{t} == {u}'),
         "stop only when the dequeued vertex equals the goal",stop)
    need(isinstance(visit,A.For) and not visit.orelse and matches(visit.iter,f'{g}[{u}]'),
         "expand the current vertex in adjacency order",visit)
    v=bind('neighbor',var(visit.target),visit)
    guard=visit.body[0]
    need(isinstance(guard,A.If) and not guard.orelse,"missing first-discovery guard",guard)
    if len(visit.body)==1:
        need(matches(guard.test,f'{v} not in {p}',f'not ({v} in {p})'),"wrong membership guard",guard)
        effects=guard.body
        guard_form='not in'
    else:
        need(matches(guard.test,f'{v} in {p}') and len(guard.body)==1 and isinstance(guard.body[0],A.Continue),
             "expected continue for already seen vertices",guard)
        effects=visit.body[1:]
        guard_form='continue'
    need(len(effects)==2,"one discovery must mark and enqueue exactly once",guard)
    mark=f'{p}[{v}] = {u}'
    push=f'{q}.append({v})'
    mark_first=matches(effects[0],mark)
    need(matches(effects[0],mark if mark_first else push) and matches(effects[1],push if mark_first else mark),
         "expected exactly one parent assignment and one FIFO insertion",guard)
    body=stop.body
    need(3<=len(body)<=5,"expected a path reconstruction loop",stop)
    r=bind('output',assign_name(body[0]),body[0])
    walk=body[1]
    need(isinstance(walk,A.While) and not walk.orelse and len(walk.body)==2 and
         matches(walk.test,f'{u} != {s}',f'{s} != {u}'),"walk parents to the source",walk)
    follow=f'{u} = {p}[{u}]'
    append=f'{r}.append({u})'
    if matches(body[0].value,'[]'):
        need(matches(walk.body[0],append) and matches(walk.body[1],follow) and
             matches(body[2],f'{r}.append({s})',append),"must emit every vertex once, including source",walk)
        rest=body[3:]
        seed='empty'
    else:
        need(matches(body[0].value,f'[{u}]') and matches(walk.body[0],follow)
             and matches(walk.body[1],append),"must emit every vertex once, starting with goal",walk)
        rest=body[2:]
        seed='goal'
    if len(rest)==2:
        need(matches(rest[0],f'{r}.reverse()') and matches(rest[1],f'return {r}'),
             "reverse the completed path and return it",stop)
        reverse='in-place'
    else:
        need(len(rest)==1 and matches(rest[0],f'return {r}[::-1]',f'return list(reversed({r}))',
             f'return reversed({r})'),"return the path in forward order",stop)
        reverse='slice' if isinstance(rest[0].value,A.Subscript) else 'reversed'
    ir=dict(capacity=c,degree=d,name=fn.name,roles=roles,sha256=sha256(src.encode()).hexdigest(),
            types={g:f'Graph[{c},{d}]',s:'u8',t:'u8',u:'u8',v:'u8',p:'Map[u8,u8]',q:'Deque[u8]',r:f'Path[{c}]'},
            ops=list(CANONICAL_OPS),
            evidence=dict(guard=guard_form,discovery_mark_first=mark_first,path_seed=seed,reversal=reverse,
              loop=loop.lineno,discovery=guard.lineno,walk=walk.lineno,distinct_bindings=len(used)))
    return fn,ir

def analyze(src):
    """Normalize only fully recognized data flow. Unsupported programs fail closed."""
    return recover(src)[1]

class _Return(Exception):pass
class _Continue(Exception):pass

def interpret(src,rows,start,goal):
    """Walk the original validated AST, independently of the optimizer and generated C."""
    fn,ir=recover(src)
    n=len(rows)
    valid=lambda v:type(v) is int and 0<=v<n
    need(1<=n<=ir['capacity'] and valid(start) and valid(goal),"input outside Graph bounds")
    need(all(len(row)<=ir['degree'] and all(map(valid,row)) for row in rows),"invalid adjacency row")
    env=dict(zip((p.arg for p in fn.args.args),(tuple(map(tuple,rows)),start,goal)))
    trace=[]
    def read(e):
        if isinstance(e,A.Name):return env[e.id]
        if isinstance(e,A.Constant):return e.value
        if isinstance(e,A.List):return [read(x) for x in e.elts]
        if isinstance(e,A.Dict):return {read(k):read(v) for k,v in zip(e.keys,e.values)}
        if isinstance(e,A.Subscript):return read(e.value)[read(e.slice)]
        if isinstance(e,A.Slice):return slice(None,None,-1)
        if isinstance(e,A.UnaryOp) and isinstance(e.op,A.Not):return not read(e.operand)
        if isinstance(e,A.Compare):
            x,y=read(e.left),read(e.comparators[0])
            op=e.ops[0]
            if isinstance(op,A.Eq):return x==y
            if isinstance(op,A.NotEq):return x!=y
            if isinstance(op,A.Gt):return x>y
            if isinstance(op,A.In):return x in y
            if isinstance(op,A.NotIn):return x not in y
        if isinstance(e,A.Call):
            args=[read(a) for a in e.args]
            if isinstance(e.func,A.Name):
                return {'deque':deque,'list':list,'reversed':reversed,'len':len}[e.func.id](*args)
            obj=read(e.func.value)
            if e.func.attr=='append':return obj.append(args[0])
            if e.func.attr=='reverse':return obj.reverse()
            if e.func.attr=='popleft':
                u=obj.popleft()
                trace.append([u,env[ir['roles']['parent']][u]])
                return u
        raise ValueError("unsupported expression")
    def block(stmts):
        for st in stmts:
            if isinstance(st,A.Assign):
                target=st.targets[0]
                value=read(st.value)
                if isinstance(target,A.Name):env[target.id]=value
                else:read(target.value)[read(target.slice)]=value
            elif isinstance(st,A.Expr):read(st.value)
            elif isinstance(st,A.If):
                if read(st.test):block(st.body)
            elif isinstance(st,A.For):
                for x in read(st.iter):
                    env[st.target.id]=x
                    try:block(st.body)
                    except _Continue:continue
            elif isinstance(st,A.Continue):raise _Continue()
            elif isinstance(st,A.While):
                fuel=n
                while read(st.test):
                    need(fuel>0,"loop fuel exhausted",st)
                    fuel-=1
                    block(st.body)
            elif isinstance(st,A.Return):raise _Return(list(read(st.value)))
            else:raise ValueError("unsupported statement")
    try:block(fn.body)
    except _Return as ret:return {'path':ret.args[0],'trace':trace}
    raise ValueError("missing return")
