import PR034V9.Sum
import PR034V9.Prime

/-! Tuples are functions of their axis labels. All local tables factor
through the specified finite residue coordinates. -/

namespace PR034V9

abbrev Point := Nat → Nat
abbrev Table := Point → Int

def put (x : Point) (p i : Nat) : Point := fun r => if r = p then i else x r

def Agrees (ps : Labels) (x y : Point) : Prop := ∀ p ∈ ps, x p % p = y p % p
def Uses {α : Sort u} (ps : Labels) (f : Point → α) : Prop :=
  ∀ ⦃x y⦄, Agrees ps x y → f x = f y

def axis (p : Nat) (w : Table) (x : Point) : Int := total p (fun i => w (put x p i))
def Lines (ps : Labels) (w : Table) : Prop := ∀ p ∈ ps, ∀ x, axis p w x = 0

def Peak (q : Nat) (K : Int) (w : Table) : Prop :=
  (∀ x, w x ≤ K) ∧ (∀ x, ∃ j, j < q ∧ w (put x q j) = K)

structure Weights (ps : Labels) (w : Table) : Prop where
  localize : Uses ps w
  lines : Lines ps w
  live : ∀ x, w x ≠ 0

variable {p q i j : Nat} {ps qs : Labels} {w : Table} {x y : Point}
  {α : Sort u} {f : Point → α}

@[simp] theorem put_here (x : Point) (p i : Nat) : put x p i p = i := by simp [put]

theorem put_there (ne : q ≠ p) (x : Point) (i : Nat) : put x p i q = x q := by
  simp [put,ne]

@[simp] theorem put_over (x : Point) (p i j : Nat) : put (put x p i) p j = put x p j := by
  funext r
  by_cases h : r = p <;> simp [put,h]

@[simp] theorem put_self (x : Point) (p : Nat) : put x p (x p) = x := by
  funext r
  by_cases h : r = p <;> simp [put,h]

theorem put_comm (ne : p ≠ q) (x : Point) (i j : Nat) :
    put (put x p i) q j = put (put x q j) p i := by
  funext r
  by_cases h : r = p
  · subst r; simp [put,ne]
  · simp [put,h]

theorem Agrees.restrict (a : Agrees ps x y) (sub : qs ⊆ ps) : Agrees qs x y :=
  fun _ m => a _ (sub m)

theorem Agrees.change (a : Agrees ps x y) (p i : Nat) :
    Agrees ps (put x p i) (put y p i) := by
  intro r m
  by_cases h : r = p
  · simp [h]
  · simp only [put_there h,a _ m]

theorem Uses.enlarge (h : Uses ps f) (sub : ps ⊆ qs) : Uses qs f :=
  fun _ _ a => h (a.restrict sub)

theorem Uses.skip (h : Uses ps f) (out : p ∉ ps) (x : Point) (i : Nat) :
    f (put x p i) = f x := by
  apply h
  intro r m
  rw [put_there (show r ≠ p by intro e; exact out (e ▸ m))]

theorem Uses.modulo (h : Uses ps f) (x : Point) (p : Nat) :
    f (put x p (x p % p)) = f x := by
  apply h
  intro r _
  by_cases e : r = p
  · simp [e]
  · rw [put_there e]

end PR034V9
