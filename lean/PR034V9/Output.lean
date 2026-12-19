import PR034V9.Prepare
import PR034V9.Mixed
import PR034V9.Pack

/-! The actual variable-length output of Section 12. Each slot
is an integer multiple of one consecutive group of pieces. -/

namespace PR034V9
namespace Plan

def width (a : Plan) (m : Nat) : Width := fun i => if a.mark i then m else 1

def part (a : Plan) (m : Nat) (y : Seq) : Portions :=
  fun i j => (if a.mark i then y (i*m+j) else block y m 0 i) * a.w i

def len (a : Plan) (b m : Nat) := span (a.width m) b

variable {ps : Labels} {m b p d : Nat} {y : Seq} {a : Plan}

theorem proper (a : Plan) (mp : 0 < m) : Proper (a.width m) := by
  intro i
  unfold width
  split <;> omega

noncomputable def out (a : Plan) (mp : 0 < m) (y : Seq) : Seq :=
  pack (a.proper mp) (a.part m y)

theorem len_pos (a : Plan) (bp : 0 < b) (mp : 0 < m) : 0 < a.len b m :=
  Nat.lt_of_lt_of_le bp ((a.proper mp).lower b)

theorem width_period (op : Period d a.mark) (m : Nat) : Period d (a.width m) := by
  intro i
  unfold width
  rw [op]

theorem part_sum (a : Plan) (m : Nat) (y : Seq) (i : Nat) :
    total (a.width m i) (a.part m y i) = block y m 0 i * a.w i := by
  unfold width part
  cases t : a.mark i with
  | false => simp
  | true =>
    simp only [if_true,total_right,block,Nat.add_zero]
    have eq : total m (fun j => y (i*m+j)) = win y (i*m) m := by
      exact (total_ext (g := fun j => y (j+i*m))
        (fun _ _ => by rw [Nat.add_comm])).trans
          (by rw [total,win_shift,Nat.zero_add])
    rw [eq]

theorem out_sum (a : Plan) (b : Nat) (mp : 0 < m) (y : Seq) :
    total (a.len b m) (a.out mp y) = weighted b (block y m 0) a.w := by
  unfold len out weighted
  rw [pack_sum]
  exact total_ext (fun _ _ => a.part_sum _ _ _)

theorem out_period (op : Period d a.mark) (wp : Period d a.w)
    (mp : 0 < m) (per : Period (d*m) y) :
    Period (a.len d m) (a.out mp y) := by
  apply pack_period _ (width_period op _)
  intro i j _
  unfold part
  rw [op,wp,Nat.add_mul,Nat.add_right_comm _ (d*m),per,block_period per 0 i]

theorem valid_length (h : Valid ps a) (pr : Primes ps) (r : p ∈ Rem ps a.chosen) (m : Nat) :
    a.len (size ps) m = p*a.len (step ps p) m := by
  have t := (width_period (h.ostep pr r) m).span_mul p
  rw [step_factor (mem_rem.mp r).1] at t
  exact t

theorem valid_shift (h : Valid ps a) (pr : Primes ps) (r : p ∈ Rem ps a.chosen) (m : Nat) :
    a.len (size ps) m / p = a.len (step ps p) m := by
  rw [valid_length h pr r,Nat.mul_div_cancel_left _ (pr.each _ (mem_rem.mp r).1).pos]

theorem out_reflect (op : Period d a.mark) (wp : Period d a.w) (live : ∀ i, a.w i ≠ 0)
    (mp : 0 < m) (per : Period (a.len d m) (a.out mp y)) :
    Period d (block y m 0) ∧
    ∀ i j, j < m → a.mark i = true → y ((i+d)*m+j) = y (i*m+j) := by
  have cyc := width_period op m
  have eq := portion_period (a.proper mp) cyc (u := a.part m y) per
  constructor
  · intro i
    have e := total_ext (f := a.part m y (i+d)) (g := a.part m y i) (eq i)
    rw [← cyc i] at e
    rw [a.part_sum,cyc i,a.part_sum,wp] at e
    exact Int.eq_of_mul_eq_mul_right (live i) e
  · intro i j l mark
    have e := eq i j (by simp [width,mark,l])
    simp only [part,op i,mark,if_true,wp i] at e
    exact Int.eq_of_mul_eq_mul_right (live i) e

end Plan

end PR034V9
