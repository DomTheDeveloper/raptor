import Std

namespace Raptor.StaticOutput

/-- The observable result is the concatenation of all successful writes. -/
def sequential {α : Type} (initial : List α) : List (List α) → List α
  | [] => initial
  | line :: lines => sequential (initial ++ line) lines

theorem concatenate {α : Type} (chunks : List (List α)) (initial : List α) :
    sequential initial chunks = initial ++ chunks.flatten := by
  induction chunks generalizing initial with
  | nil => simp [sequential]
  | cons line rest ih => simp [sequential, ih, List.append_assoc]

theorem oneBuffer {α : Type} (initial : List α) (chunks : List (List α)) :
    sequential initial [chunks.flatten] = sequential initial chunks := by
  rw [concatenate, concatenate]
  simp

/-- An interrupted write leaves the state unchanged. A short write
    consumes precisely the acknowledged prefix. -/
theorem resume {α : Type} (sent pending : List α) (count : Nat) :
    (sent ++ pending.take count) ++ pending.drop count = sent ++ pending := by
  simp [List.append_assoc]

theorem fewerRemaining {α : Type} (pending : List α) (count : Nat)
    (progress : 0 < count) (within : count ≤ pending.length) :
    (pending.drop count).length < pending.length := by
  rw [List.length_drop]
  omega

def label (n : Nat) : String :=
  if n % 3 = 0 then (if n % 5 = 0 then "FizzBuzz" else "Fizz")
  else if n % 5 = 0 then "Buzz" else toString n

def expected : String :=
  String.join ((List.range 100).map fun i => label (i+1) ++ "\n")

-- Captured from the executable. The regression test compares it byte for byte.
def actual : String := "1\n2\nFizz\n4\nBuzz\nFizz\n7\n8\nFizz\nBuzz\n11\nFizz\n13\n14\nFizzBuzz\n16\n17\nFizz\n19\nBuzz\nFizz\n22\n23\nFizz\nBuzz\n26\nFizz\n28\n29\nFizzBuzz\n31\n32\nFizz\n34\nBuzz\nFizz\n37\n38\nFizz\nBuzz\n41\nFizz\n43\n44\nFizzBuzz\n46\n47\nFizz\n49\nBuzz\nFizz\n52\n53\nFizz\nBuzz\n56\nFizz\n58\n59\nFizzBuzz\n61\n62\nFizz\n64\nBuzz\nFizz\n67\n68\nFizz\nBuzz\n71\nFizz\n73\n74\nFizzBuzz\n76\n77\nFizz\n79\nBuzz\nFizz\n82\n83\nFizz\nBuzz\n86\nFizz\n88\n89\nFizzBuzz\n91\n92\nFizz\n94\nBuzz\nFizz\n97\n98\nFizz\nBuzz\n"

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem fizz100 : actual = expected := by decide +kernel

theorem fizzBytes : actual.toUTF8 = expected.toUTF8 := congrArg String.toUTF8 fizz100

theorem fizzSize : actual.utf8ByteSize = 413 := by decide +kernel

#print axioms concatenate
#print axioms oneBuffer
#print axioms resume
#print axioms fewerRemaining
#print axioms fizz100
#print axioms fizzBytes
#print axioms fizzSize
end Raptor.StaticOutput
