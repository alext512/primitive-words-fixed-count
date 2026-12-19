import PR034V9.SeedCheck

/-! Section 11 at length seven, with scale four. The last column
will be split into arbitrarily many equal parts. -/

namespace PR034V9

def matrix : List (List Int) :=
  [[4,-3,-2,-4,2,2,1],
   [-3,4,-2,2,-4,2,1],
   [-1,-1,4,2,2,-4,-2]]

def seven (n : Nat) : Seq :=
  let a := n%6
  fun j => (if a%2 = 0 then 1 else -1) * ((matrix[a%3]?.getD [])[j]?.getD 0)

theorem seven_cyclic : Period 6 seven := by
  intro i
  simp only [seven,Nat.add_mod_right]

theorem seven_rows : Rows seven 7 4 :=
  rows_of_check seven_cyclic (by decide) (by decide) (by decide +kernel)

theorem seven_mix2 : Mix seven 7 2 :=
  mix_of_check (d := 3) seven_cyclic (by decide) (by decide +kernel)

theorem seven_mix3 : Mix seven 7 3 :=
  mix_of_check (d := 2) seven_cyclic (by decide) (by decide +kernel)

theorem seven_tail (n : Nat) : seven n 6 < 4 := by
  have t : (List.range 6).all (fun i => decide (seven i 6 < 4)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at t
  have h := t (n%6) (by omega)
  rwa [seven_cyclic.modulo] at h

end PR034V9
