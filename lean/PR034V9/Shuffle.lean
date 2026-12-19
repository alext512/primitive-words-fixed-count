import PR034V9.Sum

/-! A coordinate permutation only needs range and invariance of all
finite sums. Include swaps for isolating two sections, and rotations
for converting a nonzero correlation to a positive one. -/

namespace PR034V9

structure Index (p : Nat) (σ : Nat → Nat) : Prop where
  range : ∀ i, i < p → σ i < p
  preserve : ∀ f : Seq, total p (fun i => f (σ i)) = total p f

variable {p a b i j : Nat} {f g : Seq} {σ τ : Nat → Nat}

theorem two_changes (l : a < p) (r : b < p) (ne : a ≠ b)
    (out : ∀ k, k < p → k ≠ a → k ≠ b → f k = g k) :
    total p f - total p g = (f a - g a) + (f b - g b) := by
  rw [← total_sub]
  have e : total p (fun k => f k - g k) =
      total p (fun k => (if k = a then f a - g a else 0) +
        (if k = b then f b - g b else 0)) := by
    apply total_ext
    intro k hk
    by_cases x : k = a
    · simp [x,ne]
    by_cases y : k = b
    · simp [y,Ne.symm ne]
    simp [x,y,out k hk x y]
  rw [e,total_add,total_spike l,total_spike r]

theorem Index.onto (h : Index p σ) (l : a < p) : ∃ i, i < p ∧ σ i = a := by
  apply Classical.byContradiction
  intro no
  have t := h.preserve (fun k => if k = a then 1 else 0)
  rw [total_spike l,total_vanish (fun i hi => if_neg (fun e => no ⟨i,hi,e⟩))] at t
  omega

theorem Index.comp (h : Index p σ) (k : Index p τ) : Index p (fun i => σ (τ i)) :=
  ⟨fun i l => h.range _ (k.range i l),fun f => (k.preserve (fun i => f (σ i))).trans
    (h.preserve f)⟩

theorem Index.identity (p : Nat) : Index p id := ⟨fun _ h => h,fun _ => rfl⟩

theorem Index.rotate (p t : Nat) : Index p (fun i => (i+t)%p) := by
  constructor
  · intro i l
    exact Nat.mod_lt _ (by omega)
  · intro f
    have e : Period p (fun i => f (i%p)) := by intro n; simp
    exact (total_shift e t).trans (total_ext (fun _ l => by rw [Nat.mod_eq_of_lt l]))

def flipAt (a b k : Nat) : Nat := if k = a then b else if k = b then a else k

@[simp] theorem flip_left (a b : Nat) : flipAt a b a = b := by simp [flipAt]
@[simp] theorem flip_right (a b : Nat) : flipAt a b b = a := by
  by_cases e : b = a <;> simp [flipAt,e]

theorem flip_out (x : i ≠ a) (y : i ≠ b) : flipAt a b i = i := by simp [flipAt,x,y]

theorem Index.flip (l : a < p) (r : b < p) : Index p (flipAt a b) := by
  constructor
  · intro i hi
    unfold flipAt
    split
    · exact r
    · split <;> assumption
  · intro f
    by_cases h : a = b
    · subst b
      apply total_ext
      intro i _
      by_cases e : i = a <;> simp [flipAt,e]
    have t := two_changes (f := fun i => f (flipAt a b i)) (g := f) l r h
      (fun _ _ x y => by simp only [flip_out x y])
    simp only [flip_left,flip_right] at t
    omega

theorem align (ha : a < p) (hb : b < p) (hi : i < p) (hj : j < p)
    (ne : a ≠ b) (dif : i ≠ j) :
    ∃ σ, Index p σ ∧ σ a = i ∧ σ b = j := by
  have x := Index.flip ha hi
  have away : flipAt a i b ≠ i := by simp [flipAt,Ne.symm ne]; split <;> omega
  exact ⟨_,(Index.flip (x.range b hb) hj).comp x,
    by rw [flip_left,flip_out (Ne.symm away) dif],by rw [flip_left (flipAt a i b) j]⟩

end PR034V9
