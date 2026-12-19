import PR034V9.SeedCheck

/-! The 5 by 7 array and all its rotations. Indices run in
Z/(105), with residues modulo 3, 5 and 7. A step of 35, 21 or
15 cycles exactly one of those coordinates. -/

namespace PR034V9
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def letters : List (List Nat) :=
  [[3,3,4,4,1,2,6],
   [3,4,4,0,1,5,6],
   [4,4,0,3,5,1,6],
   [4,0,3,3,6,7,2],
   [0,3,3,4,8,6,1]]

def key : List (List Int) :=
  [[-4,2,2],
   [-3,1,2],
   [-3,2,1],
   [1,-3,2],
   [1,2,-3],
   [2,-3,1],
   [2,-1,-1],
   [2,1,-3],
   [2,2,-4]]

def cell (a j : Nat) : Int :=
  let c := ((letters[a%5]?.getD [])[a%7]?.getD 0)
  ((key[c]?.getD [])[(a+j)%3]?.getD 0)

def tri (n : Nat) : Seq := cell (n%105)

theorem tri_cyclic : Period 105 tri := by
  intro i
  simp only [tri,Nat.add_mod_right]

theorem tri_rows : Rows tri 3 2 :=
  rows_of_check tri_cyclic (by decide) (by decide) (by decide +kernel)

theorem tri_mix3 : Mix tri 3 3 :=
  mix_of_check (d := 35) tri_cyclic (by decide) (by decide +kernel)

theorem tri_mix5 : Mix tri 3 5 :=
  mix_of_check (d := 21) tri_cyclic (by decide) (by decide +kernel)

theorem tri_mix7 : Mix tri 3 7 :=
  mix_of_check (d := 15) tri_cyclic (by decide) (by decide +kernel)

end PR034V9
