"""Guarded signed-word specialization of series.plan outputs for LP64.

Bounds apply to the generated computation, independent of the input domain
of the Raptor function. A miss dispatches to the original GMP computation.
"""

MAX = 2**63 - 1


def _limit(coeff, den):
    if not (1 <= den <= MAX) or max(map(abs, coeff)) > MAX:
        return 0

    def fits(n):
        r = 0
        for c in reversed(coeff):
            r = r*n + abs(c)
            if r > MAX:
                return False
        return True

    lo, hi = 0, MAX + 1
    while hi > lo+1:
        mid = (hi+lo)//2
        if fits(mid):
            lo = mid
        else:
            hi = mid
    return lo


_BOUND = f"""
def wordBound (v r : Int) : Prop := -r ≤ v ∧ v ≤ r
def wordFits (v : Int) : Prop := wordBound v {MAX}

theorem wordFitsOf {{v r : Int}} (h : wordBound v r) (k : r ≤ {MAX}) :
    wordFits v := by
  unfold wordFits
  unfold wordBound at *
  omega

theorem wordMul {{x n a b : Int}} (hx : wordBound x a) (hn : 0 ≤ n ∧ n ≤ b) :
    wordBound (x * n) (a * b) := by
  unfold wordBound at *
  have ha : 0 ≤ a := by omega
  have h := Int.mul_le_mul_of_nonneg_left hn.2 ha
  have l := Int.mul_le_mul_of_nonneg_right hx.1 hn.1
  rw [Int.neg_mul] at l
  have u := Int.mul_le_mul_of_nonneg_right hx.2 hn.1
  omega

theorem wordAdd {{x y a b : Int}} (hx : wordBound x a) (hy : wordBound y b) :
    wordBound (x + y) (a + b) := by
  unfold wordBound at *
  omega
"""


def _code(coeff, den, limit):
    # Generate the arithmetic and its proof trace together.
    cpp = [f"    int64_t a = {coeff[-1]}LL;"]
    expr = f"({coeff[-1]} : Int)"
    h = "h0"
    facts = [f"have {h} : wordBound {expr} {abs(coeff[-1])} := by unfold wordBound; decide"]
    checks = ["n", str(den), expr]
    proofs = ["by unfold wordFits wordBound; omega",
              "by unfold wordFits wordBound; decide", "wordFitsOf h0 (by decide)"]
    for j, c in enumerate(reversed(coeff[:-1]), 1):
        cpp.append("    a *= n;")
        expr = f"({expr} * n)"
        facts.append(f"have p{j} := wordMul {h} hn")
        h = f"p{j}"
        checks.append(expr)
        proofs.append(f"wordFitsOf {h} (by decide)")
        if c:
            cpp.append(f"    a += {c}LL;")
            expr = f"({expr} + ({c}))"
            facts.append(f"have c{j} : wordBound ({c}) {abs(c)} := by unfold wordBound; decide")
            facts.append(f"have a{j} := wordAdd {h} c{j}")
            h = f"a{j}"
            checks.extend([str(c), expr])
            proofs.extend([f"wordFitsOf c{j} (by decide)", f"wordFitsOf {h} (by decide)"])
    cpp.append(f"    *out = a / {den}LL;")
    checks.append(f"{expr} / {den}")
    proofs.append("hq")
    facts.extend([f"have hf := wordFitsOf {h} (by decide)",
                  f"have hq : wordFits ({expr} / {den}) := by",
                  "  unfold wordFits wordBound at hf ⊢", "  omega"])
    proof = _BOUND + f"""
set_option maxHeartbeats 2000000 in
theorem word_safe (n : Int) (hn : 0 ≤ n ∧ n ≤ {limit}) :
    """ + " ∧\n    ".join(f"wordFits ({e})" for e in checks) + " := by\n  "
    proof += "\n  ".join(facts) + "\n  exact ⟨" + ",\n    ".join(proofs) + "⟩\n"
    proof += f"""
theorem word_correct (n : Int) :
    (if n ≤ 0 then 0 else {expr}.tdiv {den}) = source n := by
  rw [optimized]
  unfold target
  split
  · rw [show n.toNat = 0 by omega]
    decide
  · have h := exactDivision n
    have e : (n.toNat : Int) = n := by omega
    rw [e] at h ⊢
    have same : {expr} = num n := by unfold num; grind
    rw [same]
    exact Int.tdiv_eq_ediv_of_dvd h

#print axioms word_safe
#print axioms word_correct
"""
    return "\n".join(cpp), proof


def enhance(plan):
    coeff, den = plan["numerator"], plan["denominator"]
    limit = _limit(coeff, den)
    body, lean = _code(coeff, den, limit) if limit else ("", "")
    guard = f"    if (n > {limit}LL) return false;\n" if 0 < limit < MAX else ""
    fast = guard + body + "\n    return true;" if limit else "    return false;"
    dispatch = f"""    if (n <= 0) return 0;
    if (n <= {limit}L) {{
        int64_t result;
        if (word_try(n.get_si(), &result)) return mpz_class(static_cast<long>(result));
    }}
""" if limit else ""
    cpp = f"""
#include <stdint.h>
static_assert(sizeof(long) == 8, "The optional word backend requires LP64.");
extern "C" bool word_try(int64_t n, int64_t* out) {{
    if (!out) return false;
    if (n <= 0) {{ *out = 0; return true; }}
{fast}
}}
mpz_class closed_auto(const mpz_class& n) {{
{dispatch}    return closed(n);
}}
"""
    return dict(plan, lean=plan["lean"]+lean, cpp=plan["cpp"]+cpp,
                word=dict(enabled=bool(limit), limit=limit, bits=64,
                          criterion="Horner absolute coefficient majorant",
                          fallback="GMP"))
