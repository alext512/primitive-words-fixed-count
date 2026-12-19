import PR034V9.Implement

/-! Expose a slot boundary even when its run is empty. The three
positions 1, c-1, x sum to c+x. The first is a guaranteed marker
and the second can be erased. -/

namespace PR034V9
abbrev Restrictions := Nat → Int → Prop

namespace Frame
variable {n i : Nat} {x y : Seq} {c : Int} {R : Restrictions}

def groups (n : Nat) : Grouping (n*3) n where
  cut := (· * 3)
  start := rfl
  stop := rfl
  grow := by intro i _; omega

def rule (c : Int) (R : Restrictions) (k : Nat) (z : Int) : Prop :=
  if k%3 = 0 then z = 1 else if k%3 = 1 then z = c-1 else R (k/3) z

def raw (c : Int) (x : Seq) : Seq := fun k =>
  if k%3 = 0 then 1 else if k%3 = 1 then c-1 else x (k/3)

def pad (n : Nat) (c : Int) (x : Seq) := wrap (n*3) (raw c x)

theorem regular (c : Int) (a : ∀ i j, i < n → Regular (slot j (R i))) :
    ∀ k, k < n*3 → Regular (slot k (rule c R k)) := by
  intro k l
  unfold rule
  by_cases e : k%3 = 0
  · simp only [e,if_true]; exact Regular.singleton k _
  by_cases t : k%3 = 1
  · simp only [if_neg e,if_pos t]; exact Regular.singleton k _
  simp only [if_neg e,if_neg t]
  exact a _ _ (by omega)

theorem pad_at (c : Int) (x : Seq) (l : i < n) :
    pad n c x (i*3) = 1 ∧ pad n c x (i*3+1) = c-1 ∧ pad n c x (i*3+2) = x i := by
  simp only [pad,wrap,raw,Nat.mod_eq_of_lt (by omega : i*3 < n*3),
    Nat.mod_eq_of_lt (by omega : i*3+1 < n*3),Nat.mod_eq_of_lt (by omega : i*3+2 < n*3)]
  simp only [show i*3%3 = 0 by omega,show (i*3+1)%3 = 1 by omega,
    show (i*3+2)%3 = 2 by omega,show (i*3+2)/3 = i by omega]
  simp

theorem ok (c : Int) (h : Meets n R x) : Meets (n*3) (rule c R) (pad n c x) := by
  intro k l
  simp only [pad,wrap,Nat.mod_eq_of_lt l,raw,rule]
  split
  · rfl
  · split
    · rfl
    · exact h _ (by omega)

theorem recover (pos : 0 < n) (p : Period (n*3) y) (a : Meets (n*3) (rule c R) y) :
    ∃ x, Period n x ∧ Meets n R x ∧ y = pad n c x := by
  let x := wrap n (fun i => y (i*3+2))
  refine ⟨x,wrap_period _ _,?_,?_⟩
  · intro i l
    have t := a (i*3+2) (by omega)
    simp only [rule,show (i*3+2)%3 = 2 by omega,show (i*3+2)/3 = i by omega] at t
    simpa [x,wrap,Nat.mod_eq_of_lt l] using t
  · apply p.initial (wrap_period _ _) (by omega)
    intro k l
    have t := a k l
    simp only [wrap,Nat.mod_eq_of_lt l,raw]
    unfold rule at t
    by_cases h : k%3 = 0
    · simpa only [if_pos h] using t
    by_cases e : k%3 = 1
    · simpa only [if_neg h,if_pos e] using t
    simp only [if_neg h,if_neg e,x,wrap,Nat.mod_eq_of_lt (by omega : k/3 < n),
      show k/3*3+2 = k by omega]

theorem applied (c : Int) (pos : 0 < n) (p : Period n x) :
    (groups n).apply ones (pad n c x) = fun i => c + x i := by
  apply Grouping.eq_out _ _ pos (fun i => congrArg (c + ·) (p i))
  intro i l
  obtain ⟨e,u,v⟩ := pad_at c x l
  simp only [groups,ones,Int.mul_one,show (i+1)*3-i*3 = 3 by omega]
  rw [win_succ,win_two,e,u,v]
  omega

end Frame

end PR034V9
