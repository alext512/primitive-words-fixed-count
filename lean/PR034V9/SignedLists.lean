import PR034V9.Unary
import PR034V9.Samples

/-! A statement using only the actual finite integer list, ordinary
list sum, and failure witnesses with in-range modular indices.
The sign reversal and union give both variants from Section 2. -/

namespace PR034V9
variable {n : Nat} {T : Labels} {R : Int → Prop} {x : Seq}

def required (R : Int → Prop) (T : Labels) (n : Nat) (x : Seq) : Prop :=
  R (total n x) ∧ ∀ p ∈ T, ¬ Period (n/p) x

def onLists (R : Int → Prop) (T : Labels) (n : Nat) : Lang Symbol := fun w =>
  ∃ zs : List Int, zs.length = n ∧ R zs.sum ∧
    (∀ p ∈ T, ∃ i, i < n ∧ zs[i]? ≠ zs[(i+n/p)%n]?) ∧ w = zs.flatMap unary

theorem onLists_iff (R : Int → Prop) (T : Labels) (pos : 0 < n) (w : List Symbol) :
    signedLanguage n (required R T n) w ↔ onLists R T n w := by
  constructor
  · rintro ⟨x,p,⟨t,a⟩,rfl⟩
    exact ⟨sample n x,sample_len ..,by rwa [sample_sum],
      fun q l => (p.failed pos _).mp (a q l),(sample_flat ..).symm⟩
  · rintro ⟨xs,rfl,t,a,rfl⟩
    have e := sample_fromCycle xs
    have p := fromCycle_per xs
    refine ⟨fromCycle xs,p,⟨?_,?_⟩,?_⟩
    · rwa [← sample_sum,e]
    · intro q l
      apply (p.failed pos _).mpr
      rw [e]
      exact a q l
    · rw [notationWord,← sample_flat,e]

/-- Theorem 2 with no period or sequence predicates in the language. -/
theorem signed_lists (pr : Primes T) (pos : 0 < n) (div : ∀ p ∈ T, p ∣ n) :
    CFL (onLists (0 < ·) T n) :=
  (signed pr pos div).congr (onLists_iff _ _ pos)

theorem required_neg (T : Labels) (n : Nat) (x : Seq) :
    Qualifies T n (fun i => x i * (-1)) ↔ required (· < 0) T n x := by
  have inv (k : Nat) : Period k (fun i => x i * (-1)) ↔ Period k x := by
    simp [Period]
  unfold Qualifies required
  rw [total_right]
  simp only [inv]
  apply and_congr_left
  intro _
  simp only [Int.mul_neg,Int.mul_one]
  omega

theorem signed_negative (pr : Primes T) (pos : 0 < n) (div : ∀ p ∈ T, p ∣ n) :
    CFL (onLists (· < 0) T n) := by
  let g : Grouping n n := ⟨id,rfl,rfl,fun _ _ => Nat.lt_succ_self _⟩
  have h : CF n (Qualifies T n) := signed_slots pr pos div
  have t := h.pull pos g (fun _ => -1) (by simp)
  have s : CF n (required (· < 0) T n) := by
    apply CF.congr _ t
    intro x p
    have e : g.apply (fun _ => -1) x = fun i => x i * (-1) := by
      apply Grouping.eq_out _ _ pos (fun i => congrArg (· * (-1)) (p i))
      intro i _
      simp [g]
    exact (congrArg (Qualifies T n) e).to_iff.trans (required_neg T n x)
  exact (s.signed pos).congr (onLists_iff _ _ pos)

theorem signed_nonzero (pr : Primes T) (pos : 0 < n) (div : ∀ p ∈ T, p ∣ n) :
    CFL (onLists (· ≠ 0) T n) := by
  apply ((signed_lists pr pos div).or (signed_negative pr pos div)).congr
  intro w
  constructor
  · rintro (⟨xs,l,u,v,e⟩ | ⟨xs,l,u,v,e⟩) <;> exact ⟨xs,l,by omega,v,e⟩
  · rintro ⟨xs,l,u,v,e⟩
    by_cases h : 0 < xs.sum
    · exact .inl ⟨xs,l,h,v,e⟩
    · exact .inr ⟨xs,l,by omega,v,e⟩

end PR034V9
