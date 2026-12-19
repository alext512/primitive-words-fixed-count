import Std

/-! A finite index type is given by an actual list covering it.
No decidable equality assumption on the index type is needed. -/

namespace PR034V9

def Enumerated (α : Type u) : Prop := ∃ xs : List α, ∀ x, x ∈ xs

def words {α : Type u} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: A.flatMap (fun x => (words A k).map (fun xs => x::xs))

theorem words_mem {α : Type u} {A xs : List α} {n : Nat}
    (l : xs.length ≤ n) (inA : ∀ x ∈ xs, x ∈ A) : xs ∈ words A n := by
  induction n generalizing xs with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)
    rw [e]; exact List.mem_cons_self
  | succ n ih =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      simp only [List.length_cons] at l
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,inA _ List.mem_cons_self,
        List.mem_map.mpr ⟨xs,ih (by omega) (fun _ m => inA _ (List.mem_cons_of_mem _ m)),rfl⟩⟩)

theorem Enumerated.of_code {α : Type u} {β : Type v} (xs : List β) (code : α → β)
    (bound : ∀ x, code x ∈ xs) (inj : ∀ x y, code x = code y → x = y) :
    Enumerated α := by
  classical
  let decode : β → List α :=
    fun t => if h : ∃ x, code x = t then [Classical.choose h] else []
  refine ⟨xs.flatMap decode,fun x => List.mem_flatMap.mpr ⟨code x,bound _,?_⟩⟩
  have yes : ∃ z, code z = code x := ⟨x,rfl⟩
  unfold decode
  rw [dif_pos yes,List.mem_singleton]
  exact inj _ _ (Classical.choose_spec yes).symm

def sample {α : Type u} (n : Nat) (f : Nat → α) := (List.range n).map f

theorem sample_eq {α : Type u} {n i : Nat} {f g : Nat → α} (e : sample n f = sample n g)
    (l : i < n) : f i = g i := by
  have a := congrArg (fun xs : List α => xs[i]?) e
  simpa [sample,List.getElem?_map,l] using a

theorem sample_mem {n k : Nat} {f : Nat → Nat} (l : n ≤ k)
    (b : ∀ i, f i ≤ k) :
    sample n f ∈ words (List.range (k+1)) k := by
  refine words_mem (by simpa [sample] using l) ?_
  intro r m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact List.mem_range.mpr (Nat.lt_succ_of_le (b _))

end PR034V9
