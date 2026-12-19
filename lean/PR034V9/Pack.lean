import PR034V9.Sum

/-! Concatenation of variable-length portions, indexed from zero.
The start of portion i is the sum of the preceding widths. -/

namespace PR034V9
abbrev Width := Nat → Nat
abbrev Portions := Nat → Seq

def span (g : Width) : Nat → Nat
  | 0 => 0
  | n+1 => span g n + g n

theorem span_step (g : Width) (n : Nat) : span g (n+1) = span g n + g n := rfl

def Proper (g : Width) := ∀ i, 0 < g i

variable {g : Width} {i j k l p b : Nat} {u : Portions}

theorem span_mono (g : Width) (le : i ≤ j) : span g i ≤ span g j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j+1
    · exact Nat.le_of_eq (congrArg _ h)
    · rw [span_step g j]; have := ih (by omega); omega

theorem Proper.lower (h : Proper g) (i : Nat) : i ≤ span g i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [span]; have := h i; omega

theorem Period.span_add (cyc : Period p g) (i : Nat) :
    span g (i+p) = span g i + span g p := by
  induction i with
  | zero => simp [span]
  | succ i ih => rw [Nat.succ_add,span,ih,cyc,span_step g i,Nat.add_right_comm]

theorem Period.span_mul (cyc : Period p g) (r : Nat) :
    span g (r*p) = r*span g p := by
  induction r with
  | zero => simp [span]
  | succ r ih => rw [Nat.succ_mul,cyc.span_add,ih,Nat.succ_mul]

theorem Proper.locate (h : Proper g) (k : Nat) :
    ∃ i j, j < g i ∧ k = span g i + j := by
  induction k with
  | zero => exact ⟨0,0,h 0,rfl⟩
  | succ k ih =>
    obtain ⟨i,j,l,e⟩ := ih
    by_cases d : j+1 < g i
    · exact ⟨i,j+1,d,by omega⟩
    · exact ⟨i+1,0,h _,by rw [span]; omega⟩

theorem locate_unique (u : j < g i) (v : l < g k) (e : span g i+j = span g k+l) :
    i = k ∧ j = l := by
  have t : i = k := by
    rcases Nat.lt_trichotomy i k with a|a|a
    · have h := span_mono g (show i+1 ≤ k from a)
      rw [span_step g i] at h
      omega
    · exact a
    · have h := span_mono g (show k+1 ≤ i from a)
      rw [span_step g k] at h
      omega
  subst i
  exact ⟨rfl,by omega⟩

noncomputable def pack (h : Proper g) (u : Portions) (k : Nat) : Int :=
  let d := h.locate k
  u (Classical.choose d) (Classical.choose (Classical.choose_spec d))

theorem pack_at (h : Proper g) (u : Portions) (l : j < g i) :
    pack h u (span g i + j) = u i j := by
  let d := h.locate (span g i+j)
  obtain ⟨a,b⟩ := Classical.choose_spec (Classical.choose_spec d)
  obtain ⟨x,y⟩ := locate_unique l a b
  unfold pack
  dsimp only
  rw [← y,← x]

theorem pack_sum (h : Proper g) (u : Portions) (b : Nat) :
    total (span g b) (pack h u) = total b (fun i => total (g i) (u i)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [span,total_join,ih,total_step]
    exact congrArg (fun z => _ + z) (total_ext (fun _ l => pack_at h _ l))

theorem pack_period (h : Proper g) (cyc : Period p g)
    (per : ∀ i j, j < g i → u (i+p) j = u i j) :
    Period (span g p) (pack h u) := by
  intro k
  obtain ⟨i,j,l,rfl⟩ := h.locate k
  have e : j < g (i+p) := by rwa [cyc]
  rw [Nat.add_right_comm,← cyc.span_add,pack_at h u e,pack_at h u l,per i j l]

theorem portion_period (h : Proper g) (cyc : Period p g)
    (per : Period (span g p) (pack h u)) (i j : Nat) (l : j < g i) :
    u (i+p) j = u i j := by
  have e : j < g (i+p) := by rwa [cyc]
  rw [← pack_at h u e,← pack_at h u l,cyc.span_add,Nat.add_right_comm,per]

end PR034V9
