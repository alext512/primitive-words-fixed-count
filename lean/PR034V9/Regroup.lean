import PR034V9.Laws

/-! Concatenate one finite grouping per full block. A boundary at
the end of a block is also the first boundary of the next. -/

namespace PR034V9

noncomputable def interleave {α : Type u} {a : Width} (ha : Proper a)
    (f : Nat → Nat → α) (k : Nat) : α :=
  let d := ha.locate k
  f (Classical.choose d) (Classical.choose (Classical.choose_spec d))

variable {a b : Width} {i j m n : Nat} {s : Seq} {u : Portions}

theorem interleave_at {α : Type u} (ha : Proper a) (f : Nat → Nat → α) (l : j < a i) :
    interleave ha f (span a i+j) = f i j := by
  let d := ha.locate (span a i+j)
  obtain ⟨p,q⟩ := Classical.choose_spec (Classical.choose_spec d)
  obtain ⟨x,y⟩ := locate_unique l p q
  unfold interleave
  dsimp only
  rw [← y,← x]

structure Refinement (a b : Width) where
  coarse : Proper a
  fine : Proper b
  inner : Nat → Nat → Nat
  start : ∀ i, inner i 0 = 0
  stop : ∀ i, inner i (a i) = b i
  grow : ∀ i j, j < a i → inner i j < inner i (j+1)

namespace Refinement

noncomputable def point (r : Refinement a b) : Width :=
  interleave r.coarse (fun i j => span b i + r.inner i j)

theorem at_start (r : Refinement a b) (i : Nat) : r.point (span a i) = span b i := by
  have t := interleave_at r.coarse (fun i j => span b i + r.inner i j) (r.coarse i)
  simpa only [Nat.add_zero,r.start,point] using t

theorem at_inner (r : Refinement a b) (l : j ≤ a i) :
    r.point (span a i+j) = span b i + r.inner i j := by
  rcases Nat.eq_or_lt_of_le l with e|lt
  · rw [e,r.stop,← span_step,← span_step,r.at_start]
  · exact interleave_at _ _ lt

noncomputable def grouping (r : Refinement a b) (n : Nat) :
    Grouping (span b n) (span a n) where
  cut := r.point
  start := r.at_start 0
  stop := r.at_start n
  grow := by
    intro k _
    obtain ⟨i,j,l,rfl⟩ := r.coarse.locate k
    rw [Nat.add_assoc,r.at_inner (Nat.le_of_lt l),r.at_inner l]
    exact Nat.add_lt_add_left (r.grow i j l) _

theorem equation (r : Refinement a b) (bp : 0 < n) (x y : Seq) (cyc : Period (span a n) y)
    (h : ∀ i j, j < a i →
      y (span a i+j) =
        win x (span b i + r.inner i j) (r.inner i (j+1)-r.inner i j)) :
    (r.grouping n).apply ones x = y := by
  apply Grouping.eq_out _ _ (Nat.lt_of_lt_of_le bp (r.coarse.lower _)) cyc
  intro k _
  obtain ⟨i,j,l,rfl⟩ := r.coarse.locate k
  simp only [grouping,ones,Nat.add_assoc (span a i) j 1,r.at_inner (Nat.le_of_lt l),
    r.at_inner l,Nat.add_sub_add_left,Int.mul_one]
  exact h i j l

end Refinement

theorem win_pack (h : Proper a) (u : Portions) (le : j+m ≤ a i) :
    win (pack h u) (span a i+j) m = win (u i) j m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [win,ih (by omega),win,Nat.add_assoc,pack_at h u (by omega)]

def unitWidth (h : Nat) : Width := fun _ => h

theorem unit_span (h i : Nat) : span (unitWidth h) i = i*h := by
  induction i with
  | zero => simp [span]
  | succ i ih => rw [span,ih,Nat.succ_mul]; rfl

theorem trivial_weight (i : Nat) : ones i ≠ 0 := Int.one_ne_zero

end PR034V9
