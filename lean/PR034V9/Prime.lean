import Std

/-! Prime labels, with no restriction on their ordering. -/

namespace PR034V9

abbrev Labels := List Nat

structure Prime (p : Nat) : Prop where
  two : 2 ≤ p
  divisor : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

structure Primes (ps : Labels) : Prop where
  each : ∀ p ∈ ps, Prime p
  unique : ps.Nodup

variable {p q : Nat} {ps qs : Labels}

theorem Prime.pos (h : Prime p) : 0 < p := Nat.lt_of_lt_of_le (by decide) h.two

theorem Prime.odd (h : Prime p) (e : p ≠ 2) : p%2 = 1 := by
  by_cases z : p%2 = 0
  · have := h.divisor 2 (Nat.dvd_of_mod_eq_zero z)
    omega
  · omega

theorem Prime.not_four (h : Prime p) : p ≠ 4 := by
  rintro rfl
  have := h.divisor 2 (by decide)
  omega

theorem Prime.not_six (h : Prime p) : p ≠ 6 := by
  rintro rfl
  have := h.divisor 2 (by decide)
  omega

theorem Prime.coprime (a : Prime p) (b : Prime q) (ne : p ≠ q) :
    Nat.gcd p q = 1 := by
  have := a.divisor _ (Nat.gcd_dvd_left p q)
  have := b.divisor _ (Nat.gcd_dvd_right p q)
  omega

theorem Primes.head (h : Primes (p::ps)) : Prime p := h.each _ List.mem_cons_self

theorem Primes.tail (h : Primes (p::ps)) : Primes ps :=
  ⟨fun _ h' => h.each _ (List.mem_cons_of_mem _ h'),(List.nodup_cons.mp h.unique).2⟩

theorem Primes.fresh (h : Primes (p::ps)) : p ∉ ps := (List.nodup_cons.mp h.unique).1

theorem Primes.restrict (h : Primes ps) (sub : qs ⊆ ps) (uniq : qs.Nodup) : Primes qs :=
  ⟨fun _ m => h.each _ (sub m),uniq⟩

theorem Primes.cons (a : Prime p) (h : Primes ps) (fresh : p ∉ ps) :
    Primes (p::ps) := by
  constructor
  · intro j mem
    rcases List.mem_cons.mp mem with rfl|b
    · exact a
    · exact h.each _ b
  · exact List.nodup_cons.mpr ⟨fresh,h.unique⟩

theorem Primes.filter (h : Primes ps) (f : Nat → Bool) : Primes (ps.filter f) :=
  h.restrict (fun _ m => (List.mem_filter.mp m).1) (h.unique.filter f)

end PR034V9
