"""Seek directly to one exact-integer Horner candidate, without replaying a prefix."""

import ast
import keyword
import math
import re

from . import scalar


_FUNCTION = re.compile(
    r"((?:(?:halt|mayhalt|finite|open) +)?def +([A-Za-z_]\w*)\(([^()\n]*)\)"
    r" *(?:-> *int)?:) *\n    return +([A-Za-z0-9_+*() -]+)\n*",
    re.ASCII,
)
_PARAM = re.compile(r" *([A-Za-z_]\w*) *: *int *", re.ASCII)


def _read(source):
    if len(source) > 8192 or not source.isascii():
        return None
    m = _FUNCTION.fullmatch(source)
    if not m or len(m[4]) > 2048:
        return None
    names = set()
    for param in m[3].split(","):
        p = _PARAM.fullmatch(param)
        if not p or p[1] in names or p[1] == m[2]:
            return None
        names.add(p[1])
    for name in names | {m[2]}:
        if keyword.iskeyword(name) or name in {"int", "bool", "true", "false"}:
            return None
    # Restrict both parsers to the same plain decimal spelling.
    for literal in re.findall(r"\b[0-9]\w*", m[4]):
        if not re.fullmatch(r"0|[1-9][0-9]*", literal):
            return None
    expr = ast.parse(m[4].strip(), mode="eval").body
    nodes = list(ast.walk(expr))
    if len(nodes) > 256:
        return None
    tree = scalar.parse(expr)
    degrees = scalar.degrees(tree)
    points = math.prod(d + 1 for d in degrees.values())
    if not degrees.keys() <= names or points > 4096 or points * len(nodes) > 65536:
        return None
    return m[1], tree


def _order(variables, rank):
    """A lexicographic permutation given its zero-based rank."""
    if not variables or rank >= math.factorial(len(variables)):
        return None
    remaining = sorted(variables)
    order = []
    while remaining:
        q, rank = divmod(rank, math.factorial(len(remaining) - 1))
        order.append(remaining.pop(q))
    return order


def _horner(poly, order):
    # Partition into x*quotient + remainder. Only the quotient may still use x.
    if not poly:
        return 0
    if not order:
        c = poly[()]
        return c if c >= 0 else ("-", 0, -c)
    x = order[0]
    quotient, remainder = {}, {}
    for term, c in poly.items():
        if x in term:
            i = term.index(x)
            quotient[term[:i] + term[i + 1:]] = c
        else:
            remainder[term] = c
    b = _horner(remainder, order[1:])
    if not quotient:
        return b
    a = _horner(quotient, order)
    negative = isinstance(a, tuple) and a[:2] == ("-", 0)
    if negative:
        a = a[2]
    product = x if a == 1 else ("*", x, a)
    if negative:
        return ("-", b, product)
    if not b:
        return product
    if isinstance(b, tuple) and b[:2] == ("-", 0):
        return ("-", product, b[2])
    return ("+", product, b)


def explore(source: str, index: int):
    """Return (source, proof steps, weighted cost), or None outside the search.

    Index zero is the ordinary scalar pass. Subsequent indices name variable
    orders, independent of earlier candidates and the state of any cache.
    The owning frontend must admit both the input and the proposed replacement.
    """
    if type(index) is not int or index < 0:
        return None
    try:
        parsed = _read(source)
        if not parsed:
            return None
        header, original = parsed
        poly = scalar.poly(original)
        if index:
            order = _order({x for term in poly for x in term}, index - 1)
            if not order:
                return None
            candidate = _horner(poly, order)
            body = scalar.text(candidate)
            if len(body) <= 2048:
                replacement = header + "\n    return " + body + "\n"
                # Check the emitted syntax too, including subtraction and signs.
                readback = _read(replacement)
                if readback and readback[1] == candidate and scalar.poly(candidate) == poly:
                    witness = scalar.prove_identity(original, candidate)
                    proof = dict(rule="integer polynomial", order=order,
                                 before=scalar.text(original), after=body, **witness)
                    return replacement, [proof], scalar.cost(candidate)
        # A candidate that exceeds the per-expression budget cannot improve
        # the incumbent, but another order may still produce a smaller tree.
        baseline, steps = scalar.rewrite(source)
        if baseline != source:
            readback = _read(baseline)
            if not readback or scalar.poly(readback[1]) != poly:
                return None
            scalar.prove_identity(original, readback[1])
            return baseline, steps, scalar.cost(readback[1])
        return source, [], scalar.cost(original)
    except (SyntaxError, ValueError, RecursionError):
        return None
