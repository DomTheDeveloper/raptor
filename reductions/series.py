"""Compile pure integer range sums to exact closed forms with Lean certificates.

No source expression is executed by Python. The synthesis engine proposes a
numerator. A finite-difference identity on the original expression, followed by
induction on List.range, is the proof obligation for the proposal.
"""
import ast
import math
from fractions import Fraction


def _require(valid, reason):
    if not valid:
        raise ValueError("SeriesError — " + reason)


def _name(node):
    return node.id if isinstance(node, ast.Name) else None


def _call(node, name):
    return (isinstance(node, ast.Call) and _name(node.func) == name and
            not node.keywords and len(node.args) == 1)


def _parse(source):
    _require(source.isascii(), "Expected ASCII Raptor source.")
    try:
        module = ast.parse(source)
    except (SyntaxError, RecursionError, ValueError) as exc:
        raise ValueError("SeriesError — Malformed source.") from exc
    _require(len(module.body) == 1 and isinstance(module.body[0], ast.FunctionDef),
             "Expected one function.")
    f = module.body[0]
    a = f.args
    _require(len(a.args) == 1 and _name(a.args[0].annotation) == "int" and
             _name(f.returns) == "int" and not
             (f.decorator_list or getattr(f, "type_params", None) or a.posonlyargs
              or a.kwonlyargs or a.vararg or a.kwarg or a.defaults),
             "Expected one int argument and an int result.")
    param = a.args[0].arg
    _require(len(f.body) == 1 and isinstance(f.body[0], ast.Return)
             and _call(f.body[0].value, "sum"), "Return a single sum.")
    comp = f.body[0].value.args[0]
    _require(isinstance(comp, ast.ListComp) and len(comp.generators) == 1,
             "Expected a list comprehension.")
    gen = comp.generators[0]
    var = _name(gen.target)
    _require(_call(gen.iter, "range") and _name(gen.iter.args[0]) == param
             and not gen.ifs and not gen.is_async and var is not None,
             "Expected one unconditional range over the input.")
    names = {f.name, param, var}
    _require(len(names) == 3 and not names & {"range", "sum", "int"},
             "Expected distinct unshadowed names.")
    return f.name, var, comp.elt


def _body(node, var):
    """Return a structural degree bound, Lean expression and sample evaluator."""
    if _name(node) == var:
        return 1, "i", lambda i: i
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return 0, str(node.value), lambda i: node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        d, s, fn = _body(node.operand, var)
        if isinstance(node.op, ast.USub):
            return d, "(-" + s + ")", lambda i: -fn(i)
        return d, s, fn
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
        d, a, f = _body(node.left, var)
        e, b, g = _body(node.right, var)
        if isinstance(node.op, ast.Mult):
            return d+e, f"({a} * {b})", lambda i: f(i) * g(i)
        if isinstance(node.op, ast.Add):
            return max(d, e), f"({a} + {b})", lambda i: f(i) + g(i)
        return max(d, e), f"({a} - {b})", lambda i: f(i) - g(i)
    raise ValueError("SeriesError — Expected integer literals, the loop index and +, - or *.")


def _fit(bound, fn):
    # F(n) is a polynomial of degree at most bound+1. Express it first
    # on the Newton basis, then convert to a common integer denominator.
    values = [0]
    for i in range(bound+1):
        values.append(values[-1] + fn(i))
    poly = [Fraction(0)] * len(values)
    basis = [Fraction(1)]  # choose(t,0)
    heads = []
    for k in range(len(values)):
        heads.append(values[0])
        for j, value in enumerate(basis):
            poly[j] += values[0] * value
        values = [b-a for a,b in zip(values, values[1:])]
        # choose(t,k+1) = choose(t,k) * (t-k)/(k+1)
        basis = [(p-k*q)/(k+1) for p,q in
                 zip([Fraction(0)] + basis, basis + [Fraction(0)])]
    while len(poly) > 1 and not poly[-1]:
        poly.pop()
    denom = math.lcm(*(c.denominator for c in poly))
    return [int(c*denom) for c in poly], denom, heads


def _horner(coeff):
    s = str(coeff[-1]) if coeff[-1] >= 0 else f"({coeff[-1]})"
    for x in reversed(coeff[:-1]):
        s = "n" if s == "1" else "(-n)" if s == "(-1)" else f"({s} * n)"
        if x:
            s = f"({s} {'+' if x > 0 else '-'} {abs(x)})"
    return s


def _display(coeff, den):
    result = ""
    for power in reversed(range(len(coeff))):
        c = coeff[power]
        if not c:
            continue
        term = "n" if power == 1 else f"n^{power}" if power else ""
        if abs(c) != 1 or not term:
            term = str(abs(c)) + ("*" if term else "") + term
        if result:
            result += " - " if c < 0 else " + "
        elif c < 0:
            result = "-"
        result += term
    if den > 1:
        return f"({result}) / {den}"
    return result or "0"


def _proof(expr, num, den):
    return f"""import Std

def body ({"i" if "i" in expr else "_i"} : Int) : Int := {expr}
def num ({"n" if "n" in num else "_n"} : Int) : Int := {num}
def source (n : Int) : Int :=
  ((List.range n.toNat).map (fun i : Nat => body i)).sum
def target (n : Int) : Int := num n.toNat / {den}

set_option maxHeartbeats 1500000 in
theorem step (i : Int) : num (i + 1) = num i + body i * {den} := by
  unfold num body
  grind

theorem cert (m : Nat) :
    ((List.range m).map (fun i : Nat => body i)).sum * {den} = num m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Int.add_mul, ih]
    simp [step]

theorem exactDivision (n : Int) : ({den} : Int) ∣ num n.toNat := by
  rw [← cert n.toNat]
  exact Int.dvd_mul_left _ _

theorem optimized (n : Int) : source n = target n := by
  unfold source target
  rw [← cert n.toNat, Int.mul_ediv_cancel _ (by decide : ({den}:Int) ≠ 0)]

#print axioms optimized
"""


def _literal(value):
    if abs(value) <= 2147483647:
        return str(value)
    return f'mpz_class("{value}", 10)'


def _cpp(coeff, den):
    code = ["mpz_class closed(const mpz_class& n) {"]
    if len(coeff) == 1:
        return "\n".join(code + ["    (void)n;", "    return 0;", "}"]) + "\n"
    code.append("    if (n <= 0) return 0;")
    rest = coeff[:-1]
    if abs(coeff[-1]) == 1:
        code.append("    mpz_class a = " + ("n;" if coeff[-1] == 1 else "-n;"))
        first = True
    else:
        code.append(f"    mpz_class a = {_literal(coeff[-1])};")
        first = False
    for x in reversed(rest):
        if not first:
            code.append("    a *= n;")
        if x:
            code.append(f"    a {'+=' if x > 0 else '-='} {_literal(abs(x))};")
        first = False
    if den != 1:
        if den < 2**32:
            code.append(f"    mpz_divexact_ui(a.get_mpz_t(), a.get_mpz_t(), {den}UL);")
        else:
            code.append(f'    const mpz_class den("{den}", 10);')
            code.append("    mpz_divexact(a.get_mpz_t(), a.get_mpz_t(), den.get_mpz_t());")
    return "\n".join(code + ["    return a;", "}"]) + "\n"


def plan(source: str) -> dict:
    name, var, expr = _parse(source)
    try:
        bound, body, fn = _body(expr, var)
        coeff, denom, heads = _fit(bound, fn)
        numerator = _horner(coeff)
        formula = _display(coeff, denom)
        return dict(name=name, degree=max(0,len(coeff)-2), degree_bound=bound,
                    numerator=coeff, denominator=denom, horner_numerator=numerator,
                    newton_differences=heads, formula=formula,
                    domain="n = max(input, 0)", lean=_proof(body,numerator,denom),
                    cpp=_cpp(coeff,denom))
    except (RecursionError, OverflowError, ValueError) as e:
        if isinstance(e, ValueError) and str(e).startswith("SeriesError"):
            raise
        raise ValueError("SeriesError — Could not synthesize this expression.") from e
