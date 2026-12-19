import PR034V9.Period

/-! A constructive reachability argument for the two residues. The
orbit of a point in a q-cycle under p-steps is invariant under both
p and q, hence is the whole cycle when their gcd equals one. -/

namespace PR034V9
variable {p q : Nat} {P Q : Nat → Prop}

theorem joint (ph : 0 < p) (qh : 0 < q) (cop : Nat.gcd p q = 1)
    (hp : Period p P) (hq : Period q Q) (one : ∃ i, P i) (two : ∃ j, Q j) :
    ∃ w, w < p*q ∧ P w ∧ Q w := by
  let R : Nat → Prop := fun n => ∃ k : Nat, Q (n+p*k)
  have a : Period p R := by
    intro n
    apply propext
    constructor
    · rintro ⟨k,h⟩
      exact ⟨k+1,by rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm]; exact h⟩
    · rintro ⟨k,h⟩
      refine ⟨k+q-1,?_⟩
      have i : (k+q-1).succ = k+q := by omega
      have eq : n+p+p*(k+q-1) = n+p*k+q*p := by
        rw [Nat.add_right_comm,Nat.add_assoc,← Nat.mul_succ,i,Nat.mul_add,Nat.mul_comm p q,
          Nat.add_assoc]
      rw [eq,hq.multiple p]
      exact h
  have b : Period q R := by
    intro n
    apply propext
    constructor
    · rintro ⟨k,h⟩
      rw [Nat.add_right_comm,hq] at h
      exact ⟨k,h⟩
    · rintro ⟨k,h⟩
      exact ⟨k,by rw [Nat.add_right_comm,hq]; exact h⟩
  obtain ⟨i,x⟩ := one
  obtain ⟨j,y⟩ := two
  have yes : R j := ⟨0,by simpa using y⟩
  rw [a.constant b cop j i] at yes
  obtain ⟨k,z⟩ := yes
  have w : P (i+p*k) := by rw [hp.multiple k]; exact x
  have t := (hq.multiple p)
  rw [Nat.mul_comm] at t
  exact ⟨_,Nat.mod_lt (i+p*k) (Nat.mul_pos ph qh),
    by rw [(hp.multiple q).modulo]; exact w,by rw [t.modulo]; exact z⟩

theorem crt (ph : 0 < p) (qh : 0 < q) (cop : Nat.gcd p q = 1) (a b : Nat) :
    ∃ i, i < p*q ∧ i%p = a%p ∧ i%q = b%q := by
  exact joint (P := fun i => i%p = a%p) (Q := fun i => i%q = b%q) ph qh cop
    (by intro i; simp) (by intro i; simp) ⟨a,rfl⟩ ⟨b,rfl⟩

end PR034V9
