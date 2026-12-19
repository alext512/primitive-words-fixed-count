import PR034V9.Segment

/-! The inverse map for a grouping. Each input unit expands to a
nonempty run of one label. Its signed amount includes the multiplier
of the unique group that contains this input slot. -/

namespace PR034V9
variable {n m i j k : Nat} {x : Seq}

def alphabet (n : Nat) : Tape :=
  (List.range n).flatMap (fun i => [(i,false),(i,true)])

theorem alphabet_iff (n : Nat) (a : Digit) : a ∈ alphabet n ↔ a.1 < n := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [alphabet]

theorem enc_alphabet (n : Nat) (x : Seq) : ∀ a ∈ enc n x, a ∈ alphabet n := by
  apply segment_all
  intro i l a h
  rw [alphabet_iff,(copies_mono _ _ a h),Nat.zero_add]
  exact l

namespace Grouping
variable (g : Grouping n m)

theorem ordered (a : i ≤ j) (b : j ≤ m) : g.cut i ≤ g.cut j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j+1
    · rw [h]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (g.grow j (by omega)))

theorem locate (l : i < n) :
    ∃ j, j < m ∧ g.cut j ≤ i ∧ i < g.cut (j+1) := by
  suffices h : ∀ k, k ≤ m → i < g.cut k → ∃ j, j < k ∧ g.cut j ≤ i ∧ i < g.cut (j+1) by
    exact h m (Nat.le_refl _) (by rwa [g.stop])
  intro k
  induction k with
  | zero => simp [g.start]
  | succ k ih =>
    intro d e
    by_cases h : i < g.cut k
    · obtain ⟨j,p,q,r⟩ := ih (by omega) h
      exact ⟨j,by omega,q,r⟩
    · exact ⟨k,by omega,by omega,e⟩

noncomputable def owner (i : Nat) :=
  if l : i < n then Classical.choose (g.locate l) else 0

theorem inside (l : i < n) :
    g.owner i < m ∧ g.cut (g.owner i) ≤ i ∧ i < g.cut (g.owner i+1) := by
  rw [owner,dif_pos l]
  exact Classical.choose_spec (g.locate l)

theorem owner_eq (h : j < m) (a : g.cut j ≤ i) (b : i < g.cut (j+1)) :
    g.owner i = j := by
  have bound := g.ordered (i := j+1) (j := m) h (Nat.le_refl _)
  rw [g.stop] at bound
  obtain ⟨l,u,v⟩ := g.inside (by omega : i < n)
  by_cases e : g.owner i < j
  · have := g.ordered (i := g.owner i+1) e (Nat.le_of_lt h); omega
  by_cases f : j < g.owner i
  · have := g.ordered (i := j+1) f (Nat.le_of_lt l); omega
  omega

noncomputable def expand (r : Seq) (a : Digit) : Tape :=
  copies (g.owner a.1) (unit a.2 * r (g.owner a.1))

theorem nonempty (r : Seq) (nz : ∀ j, j < m → r j ≠ 0) :
    ∀ a ∈ alphabet n, g.expand r a ≠ [] := by
  intro a u
  have t := nz _ (g.inside ((alphabet_iff n a).mp u)).1
  apply copies_nonempty
  unfold unit
  split <;> simp [t]

theorem expanded (r : Seq) (e : g.owner i = j) (z : Int) :
    Mono j ((copies i z).flatMap (g.expand r)) ∧
    amount ((copies i z).flatMap (g.expand r)) = z * r j := by
  have rep (k : Nat) (b : Bool) :
      Mono j ((List.replicate k (i,b)).flatMap (g.expand r)) ∧
        amount ((List.replicate k (i,b)).flatMap (g.expand r)) = (↑k * unit b) * r j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ,List.flatMap_cons,mono_append,amount_append,ih.2,
        Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_mul]
      refine ⟨⟨?_,ih.1⟩,?_⟩
      · simp [expand,e]
      · simp only [expand,e,copies_amount]; rw [Int.add_comm]
  simpa only [bit_value,copies] using rep z.natAbs (decide (0 ≤ z))

end Grouping

end PR034V9
