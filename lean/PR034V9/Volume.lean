import PR034V9.Box

/-! Sums over all tuples, sections, and integer correlations. -/

namespace PR034V9

def origin : Point := fun _ => 0
def face (p i : Nat) (f : Table) : Table := fun x => f (put x p i)
def gap (p i j : Nat) (f : Table) : Table := fun x => face p i f x - face p j f x
def vol : Labels → Table → Int
  | [], f => f origin
  | p::ps, f => total p (fun i => vol ps (face p i f))

def dot (ps : Labels) (f g : Table) := vol ps (fun x => f x * g x)

variable {p q i j : Nat} {ps qs : Labels} {f g : Table}

theorem face_comm (ne : p ≠ q) (i j : Nat) (f : Table) :
    face p i (face q j f) = face q j (face p i f) := by
  funext x
  simp only [face,put_comm ne]

theorem vol_perm (perm : ps.Perm qs) (f : Table) : vol ps f = vol qs f := by
  induction perm generalizing f with
  | nil => rfl
  | cons p _ ih =>
    rw [vol,vol]
    exact total_ext (fun _ _ => ih _)
  | swap p q ps =>
    by_cases ne : p = q
    · subst p; rfl
    simp only [vol]
    rw [total_comm q p]
    exact total_ext (fun i _ => total_ext (fun j _ => by rw [face_comm ne]))
  | trans _ _ a b => exact (a f).trans (b f)

theorem vol_sub (ps : Labels) (f g : Table) :
    vol ps (fun x => f x - g x) = vol ps f - vol ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    rw [vol,vol,vol,← total_sub]
    exact total_ext (fun i _ => ih (face p i f) (face p i g))

theorem vol_zero (ps : Labels) : vol ps (fun _ => 0) = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact total_vanish (fun _ _ => ih)

theorem vol_total (n : Nat) (ps : Labels) (f : Nat → Table) :
    vol ps (fun x => total n (fun i => f i x)) = total n (fun i => vol ps (f i)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [vol]
    rw [total_comm n p]
    exact total_ext (fun j _ => ih (fun i => face p j (f i)))

theorem vol_axis (p : Nat) (ps : Labels) (f : Table) :
    vol (p::ps) f = vol ps (axis p f) :=
  (vol_total p ps (fun i => face p i f)).symm

theorem dot_perm (perm : ps.Perm qs) (f g : Table) : dot ps f g = dot qs f g :=
  vol_perm perm _

theorem dot_step (p : Nat) (ps : Labels) (f g : Table) :
    dot (p::ps) f g = total p (fun i => dot ps (face p i f) (face p i g)) := rfl

theorem dot_gap (p a b i j : Nat) (ps : Labels) (f g : Table) :
    dot ps (gap p a b f) (gap p i j g) =
      (dot ps (face p a f) (face p i g) - dot ps (face p a f) (face p j g)) -
      (dot ps (face p b f) (face p i g) - dot ps (face p b f) (face p j g)) := by
  simp only [dot,gap,Int.sub_mul,Int.mul_sub,vol_sub]
  omega

theorem dot_axis (skip : Uses ps g) (fresh : p ∉ ps) (f : Table) :
    dot (p::ps) f g = dot ps (axis p f) g := by
  rw [dot,vol_axis,dot]
  apply congrArg (vol ps)
  funext x
  simp only [axis,skip.skip fresh,total_right]

theorem dot_sub (ps : Labels) (f g h : Table) :
    dot ps f (fun x => g x - h x) = dot ps f g - dot ps f h := by
  simp only [dot,Int.mul_sub,vol_sub]

theorem dot_total (ps : Labels) (f : Table) (n : Nat) (g : Nat → Table) :
    total n (fun i => dot ps f (g i)) = dot ps f (fun x => total n (fun i => g i x)) := by
  simp only [dot,← total_left]
  exact (vol_total n ps (fun i x => f x * g i x)).symm

end PR034V9
