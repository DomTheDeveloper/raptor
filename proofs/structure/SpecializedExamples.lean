import Std

/-! Arithmetic specifications for examples/automatic. These establish the
model identities independently of parsing, native lowering and I/O. -/
namespace Raptor.SpecializedExamples

def reference (bias : Nat) :=
  ((List.range 32).map fun i => (i + 1) * (i + bias)).sum

theorem reference_value : reference 2 = 11968 := by decide +kernel

theorem calibrate (sample : Nat) (hs : sample ≤ 65535) :
    5 * sample + reference 2 = (sample + sample*4 + 11968) % 2^32 := by
  rw [reference_value]
  omega

def batches (units : Nat) := (units + 11) / 12
def fee (cartons : Nat) :=
  if cartons ≤ 3 then 400 else 400 + 65*(cartons - 3)

theorem shipment (extra : Nat) (he : extra ≤ 100000) :
    fee (batches (48+36)) + 2*extra = (extra + extra + 660) % 2^32 := by
  change 660 + 2*extra = _
  omega

def usage (units : Nat) :=
  if units ≤ 10 then 50*units
  else if units ≤ 20 then 500 + 40*(units-10)
  else 900 + 25*(units-20)
def invoice (units rush zone : Nat) := usage units + 250*rush + 75*zone
def row (u r z : Nat) := u + r*32 + z*64

theorem exact_price (u r z : Nat) :
    invoice u r z = 25*u + 10*min 10 u + 15*min 20 u + 250*r + 75*z := by
  unfold invoice usage
  split <;> try split
  all_goals omega

theorem invoice_index (u r z : Nat) (hu : u < 32) (hr : r < 2) (hz : z < 4) :
    row u r z < 256 ∧ row u r z % 32 = u ∧ (row u r z / 32) % 2 = r ∧
    row u r z / 64 = z := by
  unfold row
  omega

def balance : Nat → Nat
  | 0 => 100000
  | n+1 => balance n * 1005 / 1000 + 5000

def deposits : Nat → Nat
  | 0 => 100000
  | n+1 => deposits n + deposits n / 200 + 5000

theorem monthly (n : Nat) : balance n = deposits n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [balance, deposits, ih]
    omega

theorem ten_years : balance 120 = 1001245 := by decide +kernel

def usedSeats (a : Nat) := ((List.range 16).filter (fun c => c % 8 ≥ a)).length
def venue (r a : Nat) :=
  ((List.range 12).map fun i => if i < r then usedSeats a else 0).sum

set_option maxHeartbeats 1600000 in
theorem all_seating : ∀ r : Fin 13, ∀ a : Fin 4,
    venue r.val a.val = r.val * (16 - 2*a.val) := by decide +kernel

#print axioms calibrate
#print axioms shipment
#print axioms exact_price
#print axioms invoice_index
#print axioms monthly
#print axioms ten_years
#print axioms all_seating
end Raptor.SpecializedExamples
