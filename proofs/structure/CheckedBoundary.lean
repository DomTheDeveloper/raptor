import Std

namespace Raptor.CheckedBoundary

-- A checked entry must reject invalid arguments even when the exact body
-- does not inspect one of them. The pure body is not an equivalent ABI.
def checked {α β γ : Type} (validA : α → Bool) (validB : β → Bool)
    (body : α → β → γ) (a : α) (b : β) : Option γ :=
  if validA a && validB b then some (body a b) else none

theorem callSiteElision {α β γ : Type} (validA : α → Bool)
    (validB : β → Bool) (body : α → β → γ) (a : α) (b : β)
    (ha : validA a = true) (hb : validB b = true) :
    checked validA validB body a b = some (body a b) := by
  simp [checked, ha, hb]

theorem rejectInvalidUnused {α β γ : Type} (validA : α → Bool)
    (validB : β → Bool) (f : α → γ) (a : α) (bGood bBad : β)
    (ha : validA a = true) (hg : validB bGood = true)
    (hb : validB bBad = false) :
    checked validA validB (fun x _ => f x) a bGood ≠
      checked validA validB (fun x _ => f x) a bBad := by
  simp [checked, ha, hg, hb]

theorem noUncheckedReplacement {α β γ : Type} (validA : α → Bool)
    (validB : β → Bool) (body : α → β → γ) (a : α) (b : β)
    (hb : validB b = false) :
    checked validA validB body a b ≠ some (body a b) := by
  simp [checked, hb]

-- Exact unsigned reciprocal candidate for complementary 8-bit weights.
theorem unsignedBlendBound (x y w : Nat) (hx : x ≤ 255) (hy : y ≤ 255)
    (hw : w ≤ 255) : x*w + y*(255-w) ≤ 65025 := by
  have h1 := Nat.mul_le_mul_right w hx
  have h2 := Nat.mul_le_mul_right (255-w) hy
  have hd : 255*w + 255*(255-w) = 65025 := by
    rw [← Nat.mul_add]
    omega
  omega

theorem roundUnsignedReciprocal (n : Nat) (h : n ≤ 65025) :
    ((n+128)*257)/65536 = (n+127)/255 := by
  omega

theorem roundedBlendExact (x y w : Nat) (hx : x ≤ 255) (hy : y ≤ 255)
    (hw : w ≤ 255) :
    ((x*w + y*(255-w) + 128)*257)/65536 =
      (x*w + y*(255-w) + 127)/255 :=
  roundUnsignedReciprocal _ (unsignedBlendBound x y w hx hy hw)

end Raptor.CheckedBoundary

#print axioms Raptor.CheckedBoundary.callSiteElision
#print axioms Raptor.CheckedBoundary.rejectInvalidUnused
#print axioms Raptor.CheckedBoundary.noUncheckedReplacement
#print axioms Raptor.CheckedBoundary.unsignedBlendBound
#print axioms Raptor.CheckedBoundary.roundUnsignedReciprocal
#print axioms Raptor.CheckedBoundary.roundedBlendExact
