import PR034V9.Active
import PR034V9.Shuffle

/-! Reindex independently along each coordinate. A permutation in a
coordinate outside the support has no effect on a table. -/

namespace PR034V9

abbrev MapAxes := Nat → Nat → Nat
def Permutes (σ : MapAxes) := ∀ p, Index p (σ p)
def act (σ : MapAxes) (x : Point) : Point := fun p => σ p (x p % p)
def relabel (σ : MapAxes) (w : Table) : Table := fun x => w (act σ x)
def install (σ : MapAxes) (p : Nat) (k : Nat → Nat) : MapAxes :=
  fun q => if q = p then k else σ q

variable {p q i j : Nat} {ps : Labels} {f g : Table} {σ : MapAxes} {k : Nat → Nat}
  {K : Int}

theorem Permutes.install (h : Permutes σ) (u : Index p k) : Permutes (install σ p k) := by
  intro q
  by_cases e : q = p
  · subst q; simpa [PR034V9.install] using u
  · simpa [PR034V9.install,e] using h q

theorem act_put (hi : i < p) (x : Point) (σ : MapAxes) :
    act σ (put x p i) = put (act σ x) p (σ p i) := by
  funext r
  by_cases h : r = p
  · subst r; simp [act,Nat.mod_eq_of_lt hi]
  · simp [act,put,h]

theorem act_install (hi : i < p) (x : Point) (σ : MapAxes) (k : Nat → Nat) :
    act (install σ p k) (put x p i) = put (act σ x) p (k i) := by
  funext r
  by_cases h : r = p
  · subst r; simp [act,install,Nat.mod_eq_of_lt hi]
  · simp [act,put,h,install]

theorem Uses.relabel (u : Uses ps f) (σ : MapAxes) : Uses ps (relabel σ f) := by
  intro x y h
  apply u
  intro r m
  simp only [act,h r m]

theorem Lines.relabel (l : Lines ps f) (b : Permutes σ) : Lines ps (relabel σ f) := by
  intro p m x
  have t := (b p).preserve (fun i => f (put (act σ x) p i))
  refine (total_ext (g := fun i => f (put (act σ x) p (σ p i))) ?_).trans
    (t.trans (l p m _))
  intro i hi
  simp only [PR034V9.relabel,act_put hi]

theorem Weights.relabel (w : Weights ps f) (b : Permutes σ) : Weights ps (relabel σ f) :=
  ⟨w.localize.relabel _,w.lines.relabel b,fun _ => w.live _⟩

theorem Peak.relabel (h : Peak p K f) (b : Permutes σ) : Peak p K (relabel σ f) := by
  refine ⟨fun _ => h.1 _,fun x => ?_⟩
  obtain ⟨j,l,e⟩ := h.2 (act σ x)
  obtain ⟨i,r,hit⟩ := (b p).onto l
  exact ⟨i,r,by rw [PR034V9.relabel,act_put r,hit,e]⟩

theorem face_install (hi : i < p) (f : Table) (σ : MapAxes) (k : Nat → Nat) :
    face p i (relabel (install σ p k) f) = relabel σ (face p (k i) f) := by
  funext x
  simp only [face,relabel,act_install hi]

theorem install_dot (p : Nat) (ps : Labels) (f g : Table) (σ : MapAxes) (k : Nat → Nat) :
    dot (p::ps) f (relabel (install σ p k) g) =
      total p (fun i => dot ps (face p i f) (relabel σ (face p (k i) g))) := by
  rw [dot_step]
  exact total_ext (fun _ hi => by rw [face_install hi])

end PR034V9
