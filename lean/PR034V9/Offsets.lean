import PR034V9.Partition

/-! The retained boundary residues in increasing order, starting at
the selected one. Gaps between consecutive offsets are the piece
widths, including the last gap up to the end of the block. -/

namespace PR034V9

structure Ordered (h : Nat) (js : List Nat) : Prop where
  start : 0 ∈ js
  bound : ∀ i ∈ js, i < h
  strict : js.Pairwise (· < ·)
  limit : js.length ≤ h

def offset (h : Nat) (js : List Nat) (j : Nat) := js[j]?.getD h

def gaps (h : Nat) (js : List Nat) : Width :=
  fun i => offset h js (i%js.length + 1) - offset h js (i%js.length)

def offsets (h s : Nat) (C : List Nat) : List Nat :=
  (List.range h).filter (fun j => C.contains ((j+s)%h))

variable {h s j : Nat} {js C : List Nat}

@[simp] theorem mem_offsets : j ∈ offsets h s C ↔ j < h ∧ (j+s)%h ∈ C := by
  simp [offsets]

theorem offsets_ordered (l : s < h) (m : s ∈ C) : Ordered h (offsets h s C) := by
  refine ⟨by simp [Nat.mod_eq_of_lt l,m]; omega,fun _ a => (mem_offsets.mp a).1,
    List.pairwise_lt_range.filter _,?_⟩
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem offset_at (h : Nat) (l : j < js.length) : offset h js j = js[j] := by
  simp [offset,l]

@[simp] theorem offset_end (h : Nat) (js : List Nat) :
    offset h js js.length = h := by simp [offset]

theorem Ordered.pos (a : Ordered h js) : 0 < js.length := by
  obtain ⟨i,l,_⟩ := List.mem_iff_getElem.mp a.start
  omega

theorem Ordered.zero (a : Ordered h js) : offset h js 0 = 0 := by
  obtain ⟨i,l,e⟩ := List.mem_iff_getElem.mp a.start
  rw [offset_at h a.pos]
  by_cases zero : i = 0
  · subst i; exact e
  · have := List.pairwise_iff_getElem.mp a.strict 0 i a.pos l (by omega)
    omega

theorem Ordered.incr (a : Ordered h js) (l : j < js.length) :
    offset h js j < offset h js (j+1) := by
  rw [offset_at h l]
  by_cases t : j+1 < js.length
  · rw [offset_at h t]
    exact List.pairwise_iff_getElem.mp a.strict _ _ l t (by omega)
  · rw [show j+1 = js.length by omega,offset_end]
    exact a.bound _ (List.getElem_mem l)

theorem Ordered.index (a : Ordered h js) (l : j ≤ js.length) :
    span (gaps h js) j = offset h js j := by
  induction j with
  | zero => exact a.zero.symm
  | succ j ih =>
    have u : j < js.length := l
    have := a.incr u
    rw [span_step,ih (by omega),gaps,Nat.mod_eq_of_lt u]
    omega

theorem Ordered.partition (a : Ordered h js) : Partition h js.length (gaps h js) :=
  ⟨a.pos,fun i => Nat.sub_pos_of_lt (a.incr (Nat.mod_lt i a.pos)),
    fun i => by simp [gaps],(a.index (Nat.le_refl _)).trans (offset_end h js)⟩

theorem Ordered.member (a : Ordered h js) (l : j < js.length) :
    span (gaps h js) j ∈ js := by
  rw [a.index (Nat.le_of_lt l),offset_at h l]
  exact List.getElem_mem l

theorem Ordered.reach (a : Ordered h js) (m : j ∈ js) :
    ∃ i, i < js.length ∧ span (gaps h js) i = j := by
  obtain ⟨i,l,e⟩ := List.mem_iff_getElem.mp m
  exact ⟨i,l,by rw [a.index (Nat.le_of_lt l),offset_at h l,e]⟩

end PR034V9
