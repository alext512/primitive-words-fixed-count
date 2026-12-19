import PR034V9.Samples

/-! Words with exactly n repetitions of A followed by an arbitrary
B-run. Roots of powers are arbitrary words over the ambient alphabet.
Their run structure is a conclusion. -/

namespace PR034V9
variable {α : Type} {A B : α} {k d : Nat} {xs ys : List Nat} {u w : List α}

def Primitive (w : List α) : Prop := w ≠ [] ∧ ∀ u : List α, ∀ k, 2 ≤ k → w ≠ power u k

def runs (A B : α) (xs : List Nat) := xs.flatMap (fun x => A::List.replicate x B)

def Form (A B : α) (n : Nat) : Lang α := fun w =>
  ∃ xs : List Nat, xs.length = n ∧ w = runs A B xs

def Q (A B : α) (n : Nat) : Lang α := fun w => Primitive w ∧ Form A B n w

@[simp] theorem runs_nil (A B : α) : runs A B [] = [] := rfl
@[simp] theorem runs_cons (A B : α) (k : Nat) (xs : List Nat) :
    runs A B (k::xs) = A :: (List.replicate k B ++ runs A B xs) := by
  simp [runs]

theorem runs_head (A B : α) (h : xs ≠ []) : ∃ t, runs A B xs = A::t := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons k ks => exact ⟨_,runs_cons ..⟩

theorem runs_alphabet (A B : α) (xs : List Nat) : ∀ a ∈ runs A B xs, a = A ∨ a = B := by
  intro a m
  obtain ⟨k,_,v⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp v with rfl|e
  · exact Or.inl rfl
  · exact Or.inr ((List.eq_replicate_iff.mp (Eq.refl (List.replicate k B))).2 _ e)

theorem parse_runs (h : ∀ a ∈ w, a = A ∨ a = B) :
    ∃ k xs, w = List.replicate k B ++ runs A B xs := by
  induction w with
  | nil => exact ⟨0,[],rfl⟩
  | cons a w ih =>
    obtain ⟨k,xs,e⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    rcases h a List.mem_cons_self with rfl|rfl
    · exact ⟨0,k::xs,by rw [runs_cons,e]; rfl⟩
    · exact ⟨k+1,xs,by rw [List.replicate_succ,e]; rfl⟩

theorem runs_root (h : xs ≠ []) (eq : runs A B xs = power u k) :
    ∃ ys, u = runs A B ys := by
  obtain ⟨t,a⟩ := runs_head A B h
  have b := a.symm.trans eq
  cases k with
  | zero => simp at b
  | succ k =>
    rw [power_succ] at b
    cases u with
    | nil => exact ⟨[],rfl⟩
    | cons c v =>
      have e : A = c := (List.cons.inj b).1
      subst c
      have sub (x : α) (m : x ∈ v) : x = A ∨ x = B := by
        apply runs_alphabet A B xs
        rw [eq,power_succ]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ m)
      obtain ⟨r,zs,rfl⟩ := parse_runs sub
      exact ⟨r::zs,(runs_cons ..).symm⟩

theorem runs_power (A B : α) (xs : List Nat) (k : Nat) :
    runs A B (power xs k) = power (runs A B xs) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [power_succ,power_succ,← ih]
    exact List.flatMap_append

theorem runs_border (ne : A ≠ B) (e :
    List.replicate k B ++ runs A B xs = List.replicate d B ++ runs A B ys) :
    k = d ∧ runs A B xs = runs A B ys := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => exact ⟨rfl,e⟩
    | succ d => cases xs <;> simp [List.replicate_succ,ne] at e
  | succ k ih =>
    cases d with
    | zero => cases ys <;> simp [List.replicate_succ,Ne.symm ne] at e
    | succ d =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at e
      obtain ⟨rfl,h⟩ := ih (List.cons.inj e).2
      exact ⟨rfl,h⟩

theorem runs_injective (ne : A ≠ B) (e : runs A B xs = runs A B ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons k xs ih =>
    cases ys with
    | nil => simp at e
    | cons d ys =>
      rw [runs_cons,runs_cons] at e
      obtain ⟨rfl,h⟩ := runs_border ne (List.cons.inj e).2
      rw [ih h]

end PR034V9
