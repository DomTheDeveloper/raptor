"""Small checker. Neither invents a schedule nor invokes the compiler optimizer."""

import ast
import re

from .scalar import bare, parse, prove_identity


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def polynomial(p):
    total = 0
    for (i, j), c in p.items():
        t = c
        for x in ["q"] * i + ["p"] * j:
            t = ("*", t, x)
        total = ("+", total, t)
    return total


def row_equation(source, model):
    """Re-read the accepted AST, project one input pair and check each aligned map."""
    fn = ast.parse(re.sub(r"(?m)^    let +", "    ", bare(source))).body[-1]
    vals = {}
    quotients = iter(model["divs"])
    checks = []

    def term(n, env):
        if isinstance(n, ast.Constant) and type(n.value) == int:
            return n.value
        if isinstance(n, ast.Name):
            return env[n.id]
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return ("-", 0, term(n.operand, env))
        if isinstance(n, ast.BinOp):
            l, r = term(n.left, env), term(n.right, env)
            if isinstance(n.op, ast.Div):
                _, _, q, d = next(quotients)
                z = d.get((0, 0), 0)
                need(
                    z
                    and all(
                        k in ((0, 0), (2, 0), (0, 2)) and v * z > 0
                        for k, v in d.items()
                    ),
                    "missing strict sign",
                )
                checks.append(prove_identity(r, polynomial(d)))
                checks.append(prove_identity(l, ("*", polynomial(q), r)))
                return polynomial(q)
            return ({ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], l, r)
        if isinstance(n, ast.Subscript):
            return vals[n.value.id]
        if isinstance(n, ast.Call) and (n.func.id == "sum" or model.get("balanced")):
            return vals[n.args[0].id]
        raise ValueError("unknown projection in row proof")

    for j, stmt in enumerate(fn.body[:-1]):
        comp = stmt.value
        binding = comp.generators[0].target
        env = (
            {}
            if isinstance(binding, ast.Name)
            else dict(zip([t.id for t in binding.elts], ["q", "p"]))
        )
        t = term(comp.elt, env)
        checks.append(prove_identity(t, polynomial(model["maps"][j]["poly"])))
        vals[stmt.targets[0].id] = t
    lhs = term(fn.body[-1].value, {})
    checks.append(prove_identity(lhs, model["tree"]))
    return lhs, dict(
        name=fn.name,
        rule="pointwise integer identity and linearity of sum",
        checks=checks,
    )


def series(source, plan):
    body = ast.parse(bare(source)).body[0].body[0].value.args[0]
    x = body.generators[0].target.id

    def horner(y):
        t = 0
        for c in reversed(plan["numerator"]):
            t = ("+", ("*", t, y), c)
        return t

    need(
        plan["numerator"][0] == 0 and plan["denominator"] > 0,
        "invalid initial condition",
    )
    return dict(
        rule="zero base and polynomial finite difference",
        domain="n=max(input,0)",
        evidence=prove_identity(
            ("-", horner(("+", x, 1)), horner(x)),
            ("*", plan["denominator"], parse(body.elt)),
        ),
    )


def bundle(vs, plan):
    trees = {v["name"]: v["tree"] for v in vs}
    need(plan["outputs"] == list(trees), "wrong order")
    basis = [1] + [trees[k] for k in plan["bases"]]
    checks = []
    for key, cs in zip(plan["outputs"], plan["reconstruction"], strict=True):
        t = 0
        for c, col in zip(cs, basis, strict=True):
            t = ("+", t, ("*", c, col))
        checks.append(prove_identity(t, trees[key]))
    return dict(
        rule="exact reconstruction from shared features",
        basis=plan["features"],
        checks=checks,
    )


def image(c):
    from .image.proof import verify as verify_image

    h, w = c["input"]
    oh, ow = c["output"]
    kh, kw = c["window"]
    d = c["divisor"]
    a = c["offset"]
    need(
        min(h, w, kh, kw, oh, ow) > 0 and h == oh + kh - 1 and w == ow + kw - 1,
        "bad window",
    )
    need(d == kh * kw and 0 <= a < d and d * 255 + a < 2**32, "bad rounding")
    need(
        c["bounds"]["columnMax"] == kh * 255 and c["bounds"]["sumMax"] == d * 255,
        "bad bounds",
    )
    need(kh * 255 < 2 ** (8 * c["columnBytes"]), "bad column type")
    return dict(
        rule="valid window, rounded quotient and accumulator bounds",
        window=c["window"],
        maximum=d * 255 + a,
        result=[0, 255],
        last_read=[oh + kh - 2, ow + kw - 2],
        schedule=c["schedule"],
        schedule_validation=verify_image(c),
    )


def graph(ir, adapted):
    n = ir["capacity"]
    need(
        n == 128
        and ir["degree"] == 4
        and n - 1 < 256
        and ir["evidence"]["discovery_mark_first"],
        "ordered BFS contract failed",
    )
    return dict(
        rule="guard before narrowing, discovery before enqueue",
        narrowed=adapted,
        vertex_range=[0, n - 1],
        shapes=[[9, 7], [11, 9], [13, 9]],
        order=ir["ops"],
        queue_capacity=n,
        guard="s,t < size; checked grid ABI validates dimensions, padding, degree, adjacency and reciprocity",
    )
