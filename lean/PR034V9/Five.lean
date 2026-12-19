import PR034V9.SeedCheck

/-! When 3 is absent, reverse the sign and rotate the five entries. -/

namespace PR034V9

def pent (n : Nat) : Seq :=
  let a := n%10
  fun j => (if a%2 = 0 then 1 else -1) *
    ([2,-2,2,-1,-1] : List Int)[(a+j)%5]?.getD 0

theorem pent_cyclic : Period 10 pent := by
  intro i
  simp only [pent,Nat.add_mod_right]

theorem pent_rows : Rows pent 5 2 :=
  rows_of_check pent_cyclic (by decide) (by decide) (by decide +kernel)

theorem pent_mix2 : Mix pent 5 2 :=
  mix_of_check (d := 5) pent_cyclic (by decide) (by decide +kernel)

theorem pent_mix5 : Mix pent 5 5 :=
  mix_of_check (d := 2) pent_cyclic (by decide) (by decide +kernel)

end PR034V9
