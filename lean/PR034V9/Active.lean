import PR034V9.Volume

/-! Detect a coordinate by two sections, on the full product domain. -/

namespace PR034V9

def Active (p : Nat) (f : Table) :=
  ∃ a b, a < p ∧ b < p ∧ ∃ x, face p a f x ≠ face p b f x

def Nonzero (f : Table) := ∃ x, f x ≠ 0

def Exposed : Labels → Table → Prop
  | [], f => Nonzero f
  | p::ps, f => ∃ a b, a < p ∧ b < p ∧ a ≠ b ∧ Exposed ps (gap p a b f)

variable {p q i j : Nat} {ps qs : Labels} {f g : Table}

theorem Uses.slice (useF : Uses ps f) (p i : Nat) : Uses ps (face p i f) :=
  fun _ _ h => useF (h.change p i)

theorem Uses.tail_face (useF : Uses (p::ps) f) (i : Nat) : Uses ps (face p i f) := by
  intro x y h
  apply useF
  intro q m
  rcases List.mem_cons.mp m with rfl|a
  · simp
  · exact h.change _ _ _ a

theorem Uses.tail_gap (useF : Uses (p::ps) f) (i j : Nat) : Uses ps (gap p i j f) := by
  intro x y h
  unfold gap
  rw [useF.tail_face i h,useF.tail_face j h]

theorem Uses.tail_axis (useF : Uses (p::ps) f) : Uses ps (axis p f) :=
  fun _ _ h => total_ext (fun i _ => useF.tail_face i h)

theorem Active.indices (h : Active p f) :
    ∃ a b, a < p ∧ b < p ∧ a ≠ b ∧ Nonzero (gap p a b f) := by
  obtain ⟨a,b,l,r,x,ne⟩ := h
  exact ⟨a,b,l,r,by intro e; subst b; exact ne rfl,x,by unfold gap; omega⟩

theorem Active.member (h : Active p f) (u : Uses ps f) : p ∈ ps := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,b,_,_,x,ne⟩ := h
  exact ne ((u.skip no _ _).trans (u.skip no _ _).symm)

theorem no_change (h : ¬ Active p f) (a : i < p) (b : j < p) (x : Point) :
    f (put x p i) = f (put x p j) :=
  Classical.byContradiction (fun ne => h ⟨_,_,a,b,x,ne⟩)

theorem fixed_at (u : Uses ps f) (h : ¬ Active p f) (l : i < p) (x : Point) :
    f (put x p i) = f x :=
  (no_change h l (Nat.mod_lt _ (by omega)) x).trans (u.modulo x p)

theorem Axis_fixed (u : Uses ps f) (h : ¬ Active p f) (x : Point) :
    axis p f x = (p : Int)*f x :=
  (total_ext (g := fun _ => f x) (fun _ l => fixed_at u h l _)).trans (total_const _ _)

theorem axis_gap (ne : q ≠ p) (f : Table) (i j : Nat) :
    axis q (gap p i j f) = gap p i j (axis q f) := by
  funext x
  simp only [axis,gap,face,put_comm ne,total_sub]

theorem Lines.tail_gap (h : Lines (p::ps) f) (pr : Primes (p::ps)) (i j : Nat) :
    Lines ps (gap p i j f) := by
  intro q m x
  have ne : q ≠ p := fun e => pr.fresh (e ▸ m)
  rw [axis_gap ne]
  simp only [gap,face,h q (List.mem_cons_of_mem _ m),Int.sub_self]

theorem Lines.active (h : Lines ps f) (pr : Primes ps) (u : Uses ps f) (nz : Nonzero f)
    (m : p ∈ ps) : Active p f := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,ne⟩ := nz
  have eq := h _ m x
  rw [Axis_fixed u no] at eq
  have := (pr.each p m).pos
  exact Int.mul_ne_zero (by omega) ne eq

theorem Lines.exposed (h : Lines ps f) (pr : Primes ps) (u : Uses ps f) (nz : Nonzero f) :
    Exposed ps f := by
  induction ps generalizing f with
  | nil => exact nz
  | cons p ps ih =>
    obtain ⟨a,b,l,r,ne,k⟩ := (h.active pr u nz List.mem_cons_self).indices
    exact ⟨a,b,l,r,ne,ih (h.tail_gap pr a b) pr.tail (u.tail_gap a b) k⟩

end PR034V9
