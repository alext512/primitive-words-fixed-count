import PR034V9.Fixed
import PR034V9.Leftmost

/-! The two statements as ordinary finite production lists.
Also check that unary input lists cannot share an encoding. -/

namespace PR034V9
variable {α : Type} {A B : α} {n k d : Nat} {T : Labels} {xs ys : List Int}

theorem mark_ne (z : Int) : markSign z ≠ .stroke := by
  unfold markSign
  split
  · intro e; contradiction
  · split <;> intro e <;> contradiction

theorem mark_negative (z : Int) : markSign z = .minus ↔ z < 0 := by
  by_cases a : z < 0
  · simp [markSign,a,Int.sign_eq_neg_one_iff_neg.mpr a]
  · have t : z.sign ≠ -1 := fun e => a (Int.sign_eq_neg_one_iff_neg.mp e)
    simp only [markSign,if_neg t]
    split <;> simp [a]

theorem stroke_border (e :
    List.replicate k Symbol.stroke ++ xs.flatMap unary =
    List.replicate d Symbol.stroke ++ ys.flatMap unary) :
    k = d ∧ xs.flatMap unary = ys.flatMap unary := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => exact ⟨rfl,e⟩
    | succ d => cases xs <;> simp [unary,mark_ne,List.replicate_succ] at e
  | succ k ih =>
    cases d with
    | zero =>
      have t (z : Int) : Symbol.stroke ≠ markSign z := Ne.symm (mark_ne z)
      cases ys <;> simp [unary,t,List.replicate_succ] at e
    | succ d =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at e
      obtain ⟨rfl,h⟩ := ih (List.cons.inj e).2
      exact ⟨rfl,h⟩

theorem unary_injective (eq : xs.flatMap unary = ys.flatMap unary) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [unary]
  | cons x xs ih =>
    cases ys with
    | nil => simp [unary] at eq
    | cons y ys =>
      simp only [List.flatMap_cons,unary,List.cons_append,List.cons.injEq] at eq
      obtain ⟨a,e⟩ := stroke_border eq.2
      have t : x < 0 ↔ y < 0 := by rw [← mark_negative,← mark_negative,eq.1]
      have h : x = y := by omega
      rw [h,ih e]

theorem unary_test (R : Int → Prop) (T : Labels) (n : Nat) (xs : List Int) :
    onLists R T n (xs.flatMap unary) ↔ xs.length = n ∧ R xs.sum ∧
      ∀ p ∈ T, ∃ i, i < n ∧ xs[i]? ≠ xs[(i+n/p)%n]? := by
  constructor
  · rintro ⟨ys,l,p,q,e⟩
    obtain rfl := unary_injective e
    exact ⟨l,p,q⟩
  · exact fun ⟨l,p,q⟩ => ⟨xs,l,p,q,rfl⟩

/-- Theorem 1 with a single start symbol, a literal finite list of
productions, and the proper-power and word format tests expanded. -/
theorem fixed_grammar (ne : A ≠ B) (pos : 0 < n) :
    ∃ (M : Type) (_ : Enumerated M) (S : M) (R : List (Production M α)),
      (∀ r ∈ R, r.2.length ≤ 2) ∧
      ∀ w, Leftmost R [.inl S] w ↔
        (w ≠ [] ∧ ∀ u : List α, ∀ k : Nat, 2 ≤ k → w ≠ (List.replicate k u).flatten) ∧
        ∃ xs : List Nat, xs.length = n ∧ w = xs.flatMap (fun x => A::List.replicate x B) :=
  (fixed_count ne pos).present

/-- Theorem 2 with the same production format. Both indices in each
comparison are within the given finite integer list. -/
theorem signed_grammar (pr : Primes T) (pos : 0 < n) (div : ∀ p ∈ T, p ∣ n) :
    ∃ (M : Type) (_ : Enumerated M) (S : M) (R : List (Production M Symbol)),
      (∀ r ∈ R, r.2.length ≤ 2) ∧
      ∀ w, Leftmost R [.inl S] w ↔
        ∃ zs : List Int, zs.length = n ∧ 0 < zs.sum ∧
          (∀ p ∈ T, ∃ i, i < n ∧ zs[i]? ≠ zs[(i+n/p)%n]?) ∧ w = zs.flatMap unary :=
  (signed_lists pr pos div).present

end PR034V9
