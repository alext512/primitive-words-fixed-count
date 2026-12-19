import PR034V9.Runs

/-! Prime divisors of the separator count detect all proper powers,
including those with composite repetition exponents. -/

namespace PR034V9
variable {α : Type} {A B : α} {n p k : Nat} {f : Nat → Nat}

theorem prime_factor (h : 2 ≤ k) : ∃ p, Prime p ∧ p ∣ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases ok : ∀ d : Nat, d ∣ k → d = 1 ∨ d = k
    · exact ⟨k,⟨h,ok⟩,Nat.dvd_refl _⟩
    obtain ⟨d,bad⟩ := Classical.not_forall.mp ok
    have d1 : d ≠ 1 := fun e => bad (fun _ => Or.inl e)
    have dk : d ≠ k := fun e => bad (fun _ => Or.inr e)
    have dv : d ∣ k := Classical.byContradiction (fun u => bad (fun m => False.elim (u m)))
    have upper := Nat.le_of_dvd (by omega) dv
    have lower : d ≠ 0 := by intro e; rw [e,Nat.zero_dvd] at dv; omega
    obtain ⟨p,a,b⟩ := ih d (by omega) (by omega)
    exact ⟨p,a,Nat.dvd_trans b dv⟩

noncomputable def directions (n : Nat) : Labels := by
  classical
  exact (List.range (n+1)).filter (fun p => decide (Prime p ∧ p ∣ n))

theorem mem_directions (pos : 0 < n) :
    p ∈ directions n ↔ Prime p ∧ p ∣ n := by
  classical
  simp only [directions,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd pos h.2),h⟩⟩

theorem directions_prime (pos : 0 < n) : Primes (directions n) := by
  classical
  exact ⟨fun _ a => ((mem_directions pos).mp a).1,List.nodup_range.filter _⟩

theorem directions_div (pos : 0 < n) : ∀ p ∈ directions n, p ∣ n :=
  fun _ a => ((mem_directions pos).mp a).2

theorem repetition_shift (pos : 0 < n) (per : Period n f)
    {xs : List Nat} (e : sample n f = power xs k) (high : 2 ≤ k) :
    ∃ p ∈ directions n, Period (n/p) f := by
  obtain ⟨d,t⟩ := period_of_power pos per e
  obtain ⟨p,pr,r,rfl⟩ := prime_factor high
  have b : n = xs.length*r*p := by rw [d,Nat.mul_comm p,Nat.mul_assoc]
  have dvd : p ∣ n := ⟨xs.length*r,b.trans (Nat.mul_comm ..)⟩
  refine ⟨p,(mem_directions pos).mpr ⟨pr,dvd⟩,?_⟩
  rw [b,Nat.mul_div_cancel _ pr.pos]
  exact t.multiple _

theorem shift_power (A B : α) (pos : 0 < n)
    (m : p ∈ directions n) (t : Period (n/p) f) :
    runs A B (sample n f) = power (runs A B (sample (n/p) f)) p := by
  have e := sample_mul t p
  rw [Nat.div_mul_cancel (directions_div pos p m)] at e
  rw [e,runs_power]

theorem primitive_iff (ne : A ≠ B) (pos : 0 < n) (per : Period n f) :
    Primitive (runs A B (sample n f)) ↔ ∀ p ∈ directions n, ¬ Period (n/p) f := by
  have h : sample n f ≠ [] := by intro e; have t := sample_len n f; rw [e] at t; simp at t; omega
  constructor
  · intro a p m t
    exact a.2 _ _ ((directions_prime pos).each p m).two (shift_power A B pos m t)
  · intro miss
    obtain ⟨t,e⟩ := runs_head A B h
    refine ⟨by simp [e],?_⟩
    intro u k high eq
    obtain ⟨xs,rfl⟩ := runs_root h eq
    rw [← runs_power] at eq
    obtain ⟨p,m,y⟩ := repetition_shift pos per (runs_injective ne eq) high
    exact miss p m y

end PR034V9
