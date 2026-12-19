import PR034V9.Level

/-! Move from level d to a multiple k using a single fixed
grouping. Open slots all pass through individually. -/

namespace PR034V9
namespace Branch
variable {T : Labels} {n i j d k : Nat} {e : Branch T n} {x : Seq}

theorem Level.height_eq (a : Level e d) (b : Level e k) (div : d ∣ k) :
    e.z.h / d = e.z.h / k * (k/d) := by
  apply Nat.mul_right_cancel a.pos
  rw [a.split,Nat.mul_assoc,Nat.div_mul_cancel div,b.split]

def Level.merge (a : Level e d) (b : Level e k) (div : d ∣ k) :
    Refinement (e.widths k) (e.widths d) where
  coarse := b.proper
  fine := a.proper
  inner := fun i j => if e.z.a.mark i then j else j*(k/d)
  start := fun _ => by simp
  stop := by
    intro i
    cases t : e.z.a.mark i <;> simp [widths,t,a.height_eq b div]
  grow := by
    intro i j _
    cases t : e.z.a.mark i with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,if_false,Nat.succ_mul]
      exact Nat.lt_add_of_pos_right (Nat.div_pos (Nat.le_of_dvd b.pos div) a.pos)

theorem Level.merge_eq (a : Level e d) (b : Level e k) (div : d ∣ k)
    (x : Seq) (i j : Nat) (l : j < e.widths k i) :
    e.values k x i j =
      win (a.vector x) (span (e.widths d) i + (a.merge b div).inner i j)
        ((a.merge b div).inner i (j+1) - (a.merge b div).inner i j) := by
  cases t : e.z.a.mark i with
  | true =>
    have u : j < e.widths d i := by simpa [widths,t] using l
    simp only [merge,t,if_true,Nat.add_sub_cancel_left,win_one,a.at_slot _ u,values]
  | false =>
    simp only [merge,t,Bool.false_eq_true,if_false,Nat.succ_mul,Nat.add_sub_cancel_left]
    have z : j+1 ≤ e.z.h/k := by simpa [widths,t] using l
    have le : j*(k/d) + k/d ≤ e.widths d i := by
      rw [← Nat.succ_mul,widths,if_neg (by simp [t]),a.height_eq b div]
      exact Nat.mul_le_mul_right _ z
    unfold vector
    rw [win_pack _ _ le]
    have id : e.values d x i = fun r => block x d e.z.s (i*(e.z.h/d)+r) := by
      funext r
      simp only [values,t,Bool.false_eq_true,if_false]
    rw [id]
    have shift : (fun r => block x d e.z.s (i*(e.z.h/d)+r)) =
        (fun r => block x d e.z.s (r+i*(e.z.h/d))) := by
      funext r; rw [Nat.add_comm]
    rw [shift,win_shift,block_window,Nat.div_mul_cancel div]
    simp only [values,t,Bool.false_eq_true,if_false,block]
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc i,a.split,b.split,
      Nat.mul_assoc j,Nat.div_mul_cancel div,Nat.add_comm (j*k)]

theorem Level.descend {F : ClassOf} {P : Test} (laws : Laws F)
    (a : Level e d) (b : Level e k) (div : d ∣ k)
    (high : Along F n (e.slots k) b.vector P) :
    Along F n (e.slots d) a.vector P := by
  apply high.pull laws a.length b.length ((a.merge b div).grouping _) ones
    (fun i _ => trivial_weight i)
  intro x cyc
  exact (a.merge b div).equation e.shape.primes.pos _ _ (b.cycle cyc)
    (fun i j l => (b.at_slot _ l).trans (a.merge_eq b div x i j l))

end Branch

end PR034V9
