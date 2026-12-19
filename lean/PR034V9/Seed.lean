import PR034V9.Box

/-! A seed family is a list of q-vectors with arbitrarily many
repetitions indexed by a natural. A distribution on a label of size r
is a list of r increments with zero column sums at every translate. -/

namespace PR034V9

abbrev Seed := Nat → Seq

def Mix (w : Seed) (q r : Nat) : Prop :=
  ∃ g : Nat → Nat, ∀ n j, j < q → total r (fun i => w (n+g i) j) = 0

structure Rows (w : Seed) (q : Nat) (K : Int) : Prop where
  scale : 0 < K
  sum : ∀ a, total q (w a) = 0
  bounds : ∀ a j, j < q → w a j ≠ 0 ∧ w a j ≤ K
  high : ∀ a, ∃ j, j < q ∧ w a j = K

variable {w : Seed} {q p r t : Nat} {K : Int} {ps : Labels}

theorem Mix.add (h : Mix w q p) (k : Mix w q r) : Mix w q (p+r) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  refine ⟨fun i => if i < p then f i else g (i-p),fun n j hj => ?_⟩
  rw [total_join]
  have first : total p (fun i => w (n + (if i < p then f i else g (i-p))) j) = 0 := by
    refine (total_ext (g := fun i => w (n+f i) j) ?_).trans (h n j hj)
    intro i hi
    rw [if_pos hi]
  rw [first,Int.zero_add]
  refine (total_ext (g := fun i => w (n+g i) j) ?_).trans (k n j hj)
  intro i _
  dsimp only
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

theorem Mix.by_two (h : Mix w q 2) (e : p%2 = 0) : Mix w q p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases small : p < 2
    · have eq : p = 0 := by omega
      subst p
      exact ⟨id,fun _ _ _ => rfl⟩
    rw [show p = p-2+2 by omega]
    exact (ih (p-2) (by omega) (by omega)).add h

theorem Mix.two_three (a : Mix w q 2) (b : Mix w q 3) (lo : 2 ≤ p) : Mix w q p := by
  by_cases even : p%2 = 0
  · exact a.by_two even
  rw [show p = p-3+3 by omega]
  exact (a.by_two (by omega)).add b

theorem Mix.two_five (a : Mix w q 2) (b : Mix w q 5) (lo : 2 ≤ p) (ne : p ≠ 3) :
    Mix w q p := by
  by_cases even : p%2 = 0
  · exact a.by_two even
  rw [show p = p-5+5 by omega]
  exact (a.by_two (by omega)).add b

theorem Mix.three_five_seven (a : Mix w q 3) (b : Mix w q 5) (c : Mix w q 7)
    (lo : 3 ≤ p) (ne : p ≠ 4) : Mix w q p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases big : 8 ≤ p
    · rw [show p = p-3+3 by omega]
      exact (ih (p-3) (by omega) (by omega) (by omega)).add a
    rcases (show p = 3 ∨ p = 5 ∨ p = 6 ∨ p = 7 by omega) with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact a.add a
    · exact c

/-- Each translation of a single index map realizes all requested
zero-sum axes, before the final choice of the q-coordinate. -/
theorem seed_indices (good : Primes ps) (ok : ∀ r ∈ ps, Mix w q r) :
    ∃ a : Point → Nat, Uses ps a ∧
      ∀ p ∈ ps, ∀ (x : Point) n j, j < q →
        total p (fun i => w (n+a (put x p i)) j) = 0 := by
  induction ps with
  | nil => exact ⟨fun _ => 0,fun _ _ _ => rfl,by simp⟩
  | cons r rs ih =>
    obtain ⟨a,useA,ha⟩ := ih good.tail (fun t m => ok t (List.mem_cons_of_mem _ m))
    obtain ⟨g,hg⟩ := ok r List.mem_cons_self
    refine ⟨fun x => a x + g (x r % r),?_,?_⟩
    · intro x y eq
      dsimp only
      rw [useA (eq.restrict (fun _ m => List.mem_cons_of_mem _ m)),
        eq _ List.mem_cons_self]
    intro p hp x n j hj
    rcases List.mem_cons.mp hp with rfl|m
    · refine (total_ext (g := fun i => w (n+a x + g i) j) ?_).trans (hg _ j hj)
      intro i hi
      dsimp only
      rw [useA.skip good.fresh,put_here,Nat.mod_eq_of_lt hi,Nat.add_assoc]
    · have ne : r ≠ p := fun e => good.fresh (e.symm ▸ m)
      refine (total_ext (g := fun i => w (n+g (x r % r) + a (put x p i)) j) ?_).trans
        (ha _ m _ _ _ hj)
      intro i _
      dsimp only
      rw [put_there ne,Nat.add_assoc,Nat.add_comm (a _)]

theorem Rows.lift (row : Rows w q K) (good : Primes (q::ps))
    (ok : ∀ r ∈ ps, Mix w q r) :
    ∃ f, Weights (q::ps) f ∧ Peak q K f := by
  obtain ⟨a,useA,ha⟩ := seed_indices good.tail ok
  let f : Table := fun x => w (a x) (x q % q)
  have short (x : Point) (j : Nat) (l : j < q) :
      f (put x q j) = w (a x) j := by
    unfold f
    rw [useA.skip good.fresh,put_here,Nat.mod_eq_of_lt l]
  have bound (x : Point) := row.bounds (a x) _ (Nat.mod_lt (x q) good.head.pos)
  refine ⟨f,⟨?_,?_,fun x => (bound x).1⟩,fun x => (bound x).2,?_⟩
  · intro x y eq
    unfold f
    rw [useA (eq.restrict (fun _ m => List.mem_cons_of_mem _ m)),
      eq _ List.mem_cons_self]
  · intro p m x
    unfold axis
    rcases List.mem_cons.mp m with rfl|m
    · exact (total_ext (short x)).trans (row.sum _)
    · have ne : q ≠ p := fun e => good.fresh (e.symm ▸ m)
      simp only [f,put_there ne]
      simpa using ha _ m x 0 _ (Nat.mod_lt (x q) good.head.pos)
  · intro x
    obtain ⟨j,l,e⟩ := row.high (a x)
    exact ⟨j,l,(short x j l).trans e⟩

end PR034V9
