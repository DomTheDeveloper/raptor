"""Exact integer optimizer. No evaluation of user code, no machine-width identities."""

import ast
import collections
import itertools
import math
import re
from operator import add, mul, sub

OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.Mod: "%"}
VAL = {"+": add, "-": sub, "*": mul}


def parse(n):
    if isinstance(n, ast.Constant) and type(n.value) == int:
        return n.value
    if isinstance(n, ast.Name):
        return n.id
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
        return ("-", 0, parse(n.operand))
    if isinstance(n, ast.BinOp) and type(n.op) in OPS:
        return OPS[type(n.op)], parse(n.left), parse(n.right)
    raise ValueError("not an integer expression")


def text(t):
    if isinstance(t, tuple):
        return "(" + text(t[1]) + " " + t[0] + " " + text(t[2]) + ")"
    return str(t)


def cost(t):
    return (
        0
        if type(t) != tuple
        else {"*": 3, "+": 1, "-": 1, "/": 22, "%": 22}[t[0]] + cost(t[1]) + cost(t[2])
    )


def poly(t):
    if type(t) == str:
        return {(t,): 1}
    if type(t) == int:
        return {(): t} if t else {}
    op, l, r = t
    if op not in VAL:
        raise ValueError("non-ring operation")
    p, q = poly(l), poly(r)
    if len(p) * len(q) > 2048:
        raise ValueError("expansion budget")
    a = collections.Counter()
    if op == "*":
        for j, v in p.items():
            for k, w in q.items():
                a[tuple(sorted(j + k))] += v * w
    else:
        a.update(p)
        if op == "+":
            a.update(q)
        else:
            a.subtract(q)
    if any(len(k) > 32 or abs(v).bit_length() > 4096 for k, v in a.items()):
        raise ValueError("degree or literal exceeds rewrite budget")
    return {k: v for k, v in a.items() if v}


def form(p):
    result = 0
    for xs, c in sorted(p.items(), key=lambda z: (-len(z[0]), z[0])):
        term = abs(c)
        for x in xs:
            term = x if term == 1 else ("*", term, x)
        result = (
            term if result == 0 and c > 0 else ("+" if c > 0 else "-", result, term)
        )
    return result


def degrees(t):
    if type(t) == str:
        return {t: 1}
    if type(t) == int:
        return {}
    op, l, r = t
    if op not in VAL:
        raise ValueError("non-polynomial")
    a, b = degrees(l), degrees(r)
    return {
        k: (add if op == "*" else max)(a.get(k, 0), b.get(k, 0))
        for k in a.keys() | b.keys()
    }


def apply(t, env):
    if type(t) == str:
        return env[t]
    if type(t) == int:
        return t
    return VAL[t[0]](apply(t[1], env), apply(t[2], env))


def prove_identity(a, b):
    # Independent of the polynomial optimizer. Over Z, a degree-d polynomial
    # vanishing at d+1 distinct integers is zero. Induct on variables.
    d = degrees(("-", a, b))
    n = math.prod(x + 1 for x in d.values())
    if n > 4096:
        raise ValueError("identity grid budget")
    for pt in itertools.product(*(range(x + 1) for x in d.values())):
        env = dict(zip(d, pt))
        if apply(a, env) != apply(b, env):
            raise ValueError("false polynomial identity")
    return dict(variable_degrees=d, points=n)


def strict(t, nz):
    if type(t) == int and t:
        return "nonzero literal"
    if type(t) == str and t in nz:
        return "nonzero parameter"
    if type(t) == tuple and t[0] == "+" and type(t[2]) == int and t[2] > 0:
        a = t[1]
        if type(a) == tuple and a[0] == "*" and a[1] == a[2]:
            return "square plus positive literal"
    return None


def simplify(t, nz, proof):
    if type(t) != tuple:
        return t
    op, l, r = t
    a, b = simplify(l, nz, proof), simplify(r, nz, proof)
    tree = (op, a, b)
    if op in VAL:
        try:
            alt = form(poly(tree))
            if cost(alt) < cost(tree):
                witness = prove_identity(tree, alt)
                proof.append(
                    dict(
                        rule="integer polynomial",
                        before=text(tree),
                        after=text(alt),
                        **witness,
                    )
                )
                return alt
        except ValueError:
            pass
    elif guard := strict(b, nz):
        # d|a follows from a == q*d. Both truncating quotient and remainder
        # agree with exact arithmetic on multiples, for either sign.
        q = None
        if a == b:
            q = 1
        elif type(a) == tuple and a[0] == "*" and b in a[1:]:
            q = a[1] if a[2] == b else a[2]
        elif a == 0:
            q = 0
        elif b == 1:
            q = a
        if q is not None:
            try:
                w = prove_identity(a, ("*", q, b))
            except ValueError:
                return tree
            alt = q if op == "/" else 0
            proof.append(
                dict(
                    rule="exact multiple",
                    before=text(tree),
                    after=text(alt),
                    guard=guard,
                    quotient=text(q),
                    **w,
                )
            )
            return alt
    return tree


def bare(source):
    """Drop a halt or mayhalt claim, for readers of forms that always halt."""
    return re.sub(r"(?m)^(halt|mayhalt) +(?=def\b)", "", source)


def rewrite(source, *, cache=None, namespace=None):
    """The owning frontend must check the original and replacement with the same contract."""
    m = re.fullmatch(
        r"((?:(?:halt|mayhalt|finite|open) +)?def +[A-Za-z_]\w*\(([^()]*)\) *(?:-> *int)?:)[ \t]*\n +return +([A-Za-z0-9_+*/%() \t-]+)\s*",
        source,
        re.ASCII,
    )
    if not m or len(m[3]) > 2048:
        return source, []
    nz = set()
    for param in m[2].split(","):
        a = re.fullmatch(r" *(\w+) *(?:: *(nonzero +)?int *)?", param)
        if not a:
            return source, []
        if a[2]:
            nz.add(a[1])
    try:
        body = parse(ast.parse(m[3].strip(), mode="eval").body)
        # The exact tree and nonzero assumptions fully determine simplify().
        # Names of the enclosing function, formatting and paths are immaterial.
        key = [namespace, body, sorted(nz)]
        saved = cache.get("math", key) if cache is not None else None
        if saved is None:
            steps = []
            out = simplify(body, nz, steps)
            saved = [text(out), steps] if steps and cost(out) < cost(body) else []
            if cache is not None:
                cache.put("math", key, saved)
        if saved:
            return m[1] + "\n    return " + saved[0] + "\n", saved[1]
    except (SyntaxError, RecursionError, ValueError):
        pass
    return source, []
