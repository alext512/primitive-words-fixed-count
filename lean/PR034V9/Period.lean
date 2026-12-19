import Std

/-! Natural indices with forward cyclic continuation. No minimality
is intended by a period. The period lemmas apply to predicates too. -/

namespace PR034V9

abbrev Seq := Nat → Int

def Period {α : Sort u} (p : Nat) (f : Nat → α) := ∀ i, f (i+p) = f i

def Varies {α : Sort u} (f : Nat → α) := ∃ i j, f i ≠ f j

variable {α : Sort u} {f : Nat → α} {P Q : Nat → Prop} {p q i j : Nat}

theorem Period.multiple (h : Period p f) (n : Nat) : Period (p*n) f := by
  intro i
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]

theorem Period.modulo (h : Period p f) (i : Nat) : f (i%p) = f i := by
  have t := h.multiple (i/p) (i%p)
  rw [Nat.mod_add_div] at t
  exact t.symm

theorem Period.residue (h : Period p f) (e : i%p = j%p) : f i = f j := by
  exact (h.modulo i).symm.trans ((congrArg f e).trans (h.modulo j))

theorem Period.offset (h : Period p f) (k : Nat) : Period p (fun n => f (n+k)) := by
  intro i
  dsimp only
  rw [Nat.add_right_comm,h]

theorem Period.advance (h : Period p f) (e : i%p = j%p) (k : Nat) :
    f (i+k) = f (j+k) := (h.offset k).residue e

theorem Period.gcd (a : Period p f) (b : Period q f) : Period (Nat.gcd p q) f := by
  induction p, q using Nat.gcd.induction with
  | H0 q => rwa [Nat.gcd_zero_left]
  | H1 p q _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ a
    intro i
    have t := a.multiple (q/p) (i+q%p)
    rw [Nat.add_assoc,Nat.mod_add_div,b] at t
    exact t.symm

theorem Period.one (h : Period 1 f) (i j : Nat) : f i = f j :=
  h.residue (i := i) (j := j) (by omega)

theorem Period.constant (a : Period p f) (b : Period q f) (cop : Nat.gcd p q = 1)
    (i j : Nat) : f i = f j := by
  have t := a.gcd b
  rw [cop] at t
  exact t.one i j

theorem Varies.moved (v : Varies f) (a : Period p f) (cop : Nat.gcd p q = 1) :
    ∃ i, f i ≠ f (i+q) := by
  apply Classical.byContradiction
  intro fail
  have b : Period q f := by
    intro i
    apply Eq.symm
    exact Classical.byContradiction (fun ne => fail ⟨i,ne⟩)
  obtain ⟨i,j,ne⟩ := v
  exact ne (a.constant b cop i j)

theorem Period.find (a : Period p P) (pos : 0 < p) (e : ∃ i, P i) (s : Nat) :
    ∃ d, d < p ∧ P (s+d) := by
  obtain ⟨i,hit⟩ := e
  let j := i+p*s
  have le : s ≤ j := Nat.le_trans (Nat.le_mul_of_pos_left s pos) (Nat.le_add_left _ _)
  have x := a.multiple s i
  have t := a.multiple ((j-s)/p) (s + (j-s)%p)
  rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le le] at t
  exact ⟨_,Nat.mod_lt _ pos,t ▸ (show P j from x.symm ▸ hit)⟩

theorem Period.local_move (a : Period p f) (pos : 0 < p) (v : Varies f)
    (cop : Nat.gcd p q = 1) (s : Nat) :
    ∃ d, d < p ∧ f (s+d) ≠ f (s+d+q) := by
  have eq : Period p (fun i => f i ≠ f (i+q)) := by
    intro i
    dsimp only
    rw [a,Nat.add_right_comm i p q,a]
  exact eq.find pos (v.moved a cop) s

end PR034V9
