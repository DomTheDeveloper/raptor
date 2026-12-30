import Std

/-! Concrete payload and length entries from the generated FizzBuzz program.
The output-table regression test checks both constants against the emitter. -/
namespace Raptor.FizzPrefix
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def blob : String := "1\n2\nFizz\n4\nBuzz\nFizz\n7\n8\nFizz\nBuzz\n11\nFizz\n13\n14\nFizzBuzz\n16\n17\nFizz\n19\nBuzz\nFizz\n22\n23\nFizz\nBuzz\n26\nFizz\n28\n29\nFizzBuzz\n31\n32\nFizz\n34\nBuzz\nFizz\n37\n38\nFizz\nBuzz\n41\nFizz\n43\n44\nFizzBuzz\n46\n47\nFizz\n49\nBuzz\nFizz\n52\n53\nFizz\nBuzz\n56\nFizz\n58\n59\nFizzBuzz\n61\n62\nFizz\n64\nBuzz\nFizz\n67\n68\nFizz\nBuzz\n71\nFizz\n73\n74\nFizzBuzz\n76\n77\nFizz\n79\nBuzz\nFizz\n82\n83\nFizz\nBuzz\n86\nFizz\n88\n89\nFizzBuzz\n91\n92\nFizz\n94\nBuzz\nFizz\n97\n98\nFizz\nBuzz\n101\nFizz\n103\n104\nFizzBuzz\n106\n107\nFizz\n109\nBuzz\nFizz\n112\n113\nFizz\nBuzz\n116\nFizz\n118\n119\nFizzBuzz\n121\n122\nFizz\n124\nBuzz\nFizz\n127\n128\n"
def ends : List Nat := [0, 2, 4, 9, 11, 16, 21, 23, 25, 30, 35, 38, 43, 46, 49, 58, 61, 64, 69, 72, 77, 82, 85, 88, 93, 98, 101, 106, 109, 112, 121, 124, 127, 132, 135, 140, 145, 148, 151, 156, 161, 164, 169, 172, 175, 184, 187, 190, 195, 198, 203, 208, 211, 214, 219, 224, 227, 232, 235, 238, 247, 250, 253, 258, 261, 266, 271, 274, 277, 282, 287, 290, 295, 298, 301, 310, 313, 316, 321, 324, 329, 334, 337, 340, 345, 350, 353, 358, 361, 364, 373, 376, 379, 384, 387, 392, 397, 400, 403, 408, 413, 417, 422, 426, 430, 439, 443, 447, 452, 456, 461, 466, 470, 474, 479, 484, 488, 493, 497, 501, 510, 514, 518, 523, 527, 532, 537, 541, 545]

def record (i : Nat) : List UInt8 :=
  let n := i+1
  let v := if n%3=0 then (if n%5=0 then "FizzBuzz" else "Fizz")
           else if n%5=0 then "Buzz" else toString n
  (v ++ "\n").toUTF8.toList
def rows (n : Nat) := (List.range n).map record
def offsets (l : List (List UInt8)) := (l.map List.length).scanl (· + ·) 0

theorem blob_exact : blob.toUTF8.toList = (rows 128).flatten := by decide +kernel
theorem ends_exact : ends = offsets (rows 128) := by decide +kernel

theorem offsets_exact (lines : List (List UInt8)) (n : Nat) (hn : n ≤ lines.length) :
    (offsets lines)[n]? = some (lines.take n).flatten.length := by
  rw [offsets, List.getElem?_scanl, List.length_map, if_pos hn, List.length_flatten,
      List.sum_eq_foldl, List.map_take]

theorem slice_exact (lines : List (List UInt8)) (n : Nat) :
    lines.flatten.take (lines.take n).flatten.length = (lines.take n).flatten := by
  have split : lines.flatten = (lines.take n).flatten ++ (lines.drop n).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  rw [split, List.take_left]

def lookup (n : Nat) : Option (List UInt8) := ends[n]?.map (fun count => blob.toUTF8.toList.take count)

theorem all_prefixes (n : Nat) (hn : n ≤ 128) : lookup n = some (rows n).flatten := by
  have bound : n ≤ (rows 128).length := by simpa [rows] using hn
  have take_rows : (rows 128).take n = rows n := by
    rw [rows, ← List.map_take, List.take_range, Nat.min_eq_left hn, rows]
  rw [lookup, ends_exact, offsets_exact _ _ bound, Option.map_some, blob_exact,
      slice_exact, take_rows]
#print axioms all_prefixes
end Raptor.FizzPrefix
