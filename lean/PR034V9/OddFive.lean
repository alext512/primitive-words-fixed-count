import PR034V9.Triples

/-! A finite-group variant of the two extra entries in Section 10.
Put the cancelling pair on the same 105 translates as the triples.
The last coordinate is a product of the three seed-axis contrasts,
so the same increments work for the whole five-vector. -/

namespace PR034V9
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def contrast (a : Nat) : Int :=
  (if a%3 = 0 then 2 else -1) * (if a%5 = 0 then 4 else -1) *
    (if a%7 = 0 then 6 else -1)

def oddPent (n : Nat) : Seq :=
  let a := n%105
  fun j => if j < 3 then 24 * cell a j else if j = 3 then contrast a else -contrast a

theorem oddPent_cyclic : Period 105 oddPent := by
  intro i
  simp only [oddPent,Nat.add_mod_right]

theorem oddPent_rows : Rows oddPent 5 48 :=
  rows_of_check oddPent_cyclic (by decide) (by decide) (by decide +kernel)

theorem oddPent_mix3 : Mix oddPent 5 3 :=
  mix_of_check (d := 35) oddPent_cyclic (by decide) (by decide +kernel)

theorem oddPent_mix5 : Mix oddPent 5 5 :=
  mix_of_check (d := 21) oddPent_cyclic (by decide) (by decide +kernel)

theorem oddPent_mix7 : Mix oddPent 5 7 :=
  mix_of_check (d := 15) oddPent_cyclic (by decide) (by decide +kernel)

end PR034V9
