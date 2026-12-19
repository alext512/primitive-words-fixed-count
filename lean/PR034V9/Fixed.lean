import PR034V9.RunPeriods
import PR034V9.SignedLists

/-! The fixed-count language on actual letters. Counting a marker
in the sum of each group makes positivity automatic, including for
one separator and for words with only empty B-runs. It changes no
equality of run lengths. -/

namespace PR034V9
variable {α : Type} {A B : α} {n : Nat} {f : Nat → Nat} {x : Seq}

def counts (f : Nat → Nat) : Seq := fun i => f i

theorem counts_per (h : Period n f) : Period n (counts f) := by
  intro i
  simp only [counts,h i]

theorem counts_nonneg (n : Nat) (f : Nat → Nat) :
    Meets n (fun _ z => 0 ≤ z) (counts f) := fun _ _ => Int.natCast_nonneg _

theorem as_counts (pos : 0 < n) (p : Period n x) (h : Meets n (fun _ z => 0 ≤ z) x) :
    ∃ f, Period n f ∧ x = counts f := by
  let f := fun i => (x i).toNat
  have t : Period n f := fun i => congrArg Int.toNat (p i)
  refine ⟨f,t,p.initial (counts_per t) pos ?_⟩
  intro i l
  exact (Int.toNat_of_nonneg (h i l)).symm

theorem render_runs (A B : α) (n : Nat) (f : Nat → Nat) :
    render n (fun _ => [A]) B (counts f) = runs A B (sample n f) := by
  simp [render,counts,runs,sample_flat]

theorem count_test (ne : A ≠ B) (pos : 0 < n) (per : Period n f) :
    Qualifies (directions n) n (fun i => 1 + counts f i) ↔
      Primitive (runs A B (sample n f)) := by
  have ok : 0 < total n (fun i => 1 + counts f i) := by
    apply Positive.strict _ pos
    intro i _
    simp only [counts,Nat.zero_add]
    omega
  have eq (k : Nat) : Period k (fun i => 1 + counts f i) ↔ Period k f := by
    simp [Period,counts]
    apply forall_congr'
    intro _
    omega
  rw [primitive_iff ne pos per]
  simp only [Qualifies,ok,true_and,eq]

/-- Theorem 1. Each fixed positive separator count has its own
finite context-free grammar for exactly the primitive words of
the required form. The ambient letter type is arbitrary. -/
theorem fixed_count (ne : A ≠ B) (pos : 0 < n) : CFL (Q A B n) := by
  have h : CF n (Qualifies (directions n) n) :=
    signed_slots (directions_prime pos) pos (directions_div pos)
  apply (h.render (R := fun _ z => 0 ≤ z) pos 1 (fun _ => [A]) B
    (fun _ j _ => Regular.nonneg j)).congr
  intro w
  constructor
  · rintro ⟨x,p,t,u,rfl⟩
    obtain ⟨f,c,rfl⟩ := as_counts pos p t
    rw [render_runs]
    exact ⟨(count_test ne pos c).mp u,_,sample_len n f,rfl⟩
  · rintro ⟨a,xs,rfl,rfl⟩
    have p := fromCycle_per xs
    refine ⟨counts (fromCycle xs),counts_per p,counts_nonneg _ _,?_,?_⟩
    · apply (count_test ne pos p).mpr
      rwa [sample_fromCycle]
    · rw [render_runs,sample_fromCycle]

/-- Expanded statement. In particular the power quantifier ranges
over all words, with no supplied factorization into runs. -/
theorem fixed_explicit (ne : A ≠ B) (pos : 0 < n) :
    ∃ G : Grammar α, ∀ w, G.language w ↔
      (w ≠ [] ∧ ∀ u : List α, ∀ k : Nat, 2 ≤ k → w ≠ (List.replicate k u).flatten) ∧
      ∃ xs : List Nat, xs.length = n ∧ w = xs.flatMap (fun x => A::List.replicate x B) :=
  fixed_count ne pos

end PR034V9
