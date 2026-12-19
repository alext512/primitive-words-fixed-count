import PR034V9.Window

/-! Detect a missed period by a finite choice of cut. Consecutive
window subtraction makes the discrepancy h-periodic. Periodicity of
the original list forces its drift along an orbit to vanish. -/

namespace PR034V9
variable {f : Seq} {n p q t h s : Nat}

def block (f : Seq) (h s : Nat) : Seq := fun i => win f (i*h+s) h
def delta (f : Seq) (d : Nat) : Seq := fun i => f (i+d) - f i

theorem block_period (a : Period (p*h) f) (s : Nat) : Period p (block f h s) := by
  intro i
  unfold block
  rw [Nat.add_mul,Nat.add_right_comm]
  exact a.window _ _

theorem delta_period {d : Nat} (same : ∀ s, win f (s+d) h = win f s h) :
    Period h (delta f d) := by
  intro i
  have a := slide f i h
  have b := slide f (i+d) h
  rw [Nat.add_right_comm i d 1,same,same,Nat.add_right_comm i d h] at b
  unfold delta
  omega

theorem drift {d : Nat} (a : Period d (delta f d)) (i k : Nat) :
    f (i+d*k) = f i + (k : Int)*delta f d i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := a.multiple k i
    change f (i+d*k+d) - f (i+d*k) = delta f d i at step
    rw [Nat.mul_succ,← Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem drift_zero {d : Nat} (cyc : Period n f) (pos : 0 < n)
    (a : Period d (delta f d)) : Period d f := by
  intro i
  have t := drift a i n
  rw [Nat.mul_comm d n,cyc.multiple d] at t
  have eq : (n : Int)*delta f d i = (n : Int)*0 := by rw [Int.mul_zero]; omega
  have z := Int.eq_of_mul_eq_mul_left (by omega : (n : Int) ≠ 0) eq
  unfold delta at z
  omega

theorem all_cuts (cyc : Period n f) (pos : 0 < n) (hp : 0 < h)
    (same : ∀ s, s < h → Period p (block f h s)) : Period (p*h) f := by
  have agree (s : Nat) : win f (s+p*h) h = win f s h := by
    have e := same (s%h) (Nat.mod_lt _ hp) (s/h)
    unfold block at e
    have eq : s/h*h + s%h = s := by rw [Nat.add_comm,Nat.mod_add_div']
    rw [Nat.add_mul,Nat.add_right_comm,eq] at e
    exact e
  have a := (delta_period agree).multiple p
  rw [Nat.mul_comm h p] at a
  exact drift_zero cyc pos a

theorem detecting_cut (cyc : Period n f) (pos : 0 < n) (hp : 0 < h)
    (fail : ¬ Period (p*h) f) : ∃ s, s < h ∧ ¬ Period p (block f h s) := by
  apply Classical.byContradiction
  intro none
  apply fail
  apply all_cuts cyc pos hp
  exact fun s l => Classical.byContradiction (fun bad => none ⟨s,l,bad⟩)

theorem varies_of_miss (no : ¬ Period p f) : Varies f := by
  apply Classical.byContradiction
  intro same
  exact no (fun i => Classical.byContradiction (fun ne => same ⟨i+p,i,ne⟩))

end PR034V9
