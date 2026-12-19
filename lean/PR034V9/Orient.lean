import PR034V9.Isolation

/-! Sum over the q rotations of the chosen permutation. At least
one rotation has positive correlation if any has nonzero correlation. -/

namespace PR034V9
variable {ps : Labels} {p : Nat} {f g : Table} {σ : MapAxes}

def slideAxis (σ : MapAxes) (p t : Nat) : MapAxes :=
  install σ p (fun i => σ p ((i+t)%p))

theorem Permutes.slide (b : Permutes σ) (p t : Nat) : Permutes (slideAxis σ p t) :=
  b.install ((b p).comp (Index.rotate p t))

theorem slide_zero (σ : MapAxes) (p : Nat) (g : Table) :
    relabel (slideAxis σ p 0) g = relabel σ g := by
  funext x
  apply congrArg g
  funext r
  by_cases e : r = p <;> simp [act,slideAxis,install,e]

theorem slide_value (σ : MapAxes) (p t : Nat) (g : Table) (x : Point) :
    relabel (slideAxis σ p t) g x =
    g (put (act σ x) p (σ p ((t+x p%p)%p))) := by
  apply congrArg g
  funext r
  by_cases e : r = p
  · subst r; simp [act,slideAxis,install,Nat.add_comm t]
  · simp [act,slideAxis,install,e,put]

theorem slide_sum (b : Permutes σ) (m : p ∈ ps) (L : Lines ps g) (f : Table) :
    total p (fun t => dot ps f (relabel (slideAxis σ p t) g)) = 0 := by
  rw [dot_total ps f p (fun t => relabel (slideAxis σ p t) g)]
  have sum : (fun x => total p (fun t => relabel (slideAxis σ p t) g x)) =
      (fun _ => 0) := by
    funext x
    simp only [slide_value]
    exact (((b p).comp (Index.rotate p (x p%p))).preserve
      (fun i => g (put (act σ x) p i))).trans (L p m _)
  rw [sum]
  simp only [dot,Int.mul_zero,vol_zero]

theorem orient (b : Permutes σ) (pr : Primes ps) (m : p ∈ ps) (L : Lines ps g)
    (ne : dot ps f (relabel σ g) ≠ 0) :
    ∃ τ, Permutes τ ∧ 0 < dot ps f (relabel τ g) := by
  apply Classical.byContradiction
  intro no
  have le (t : Nat) (_ : t < p) : dot ps f (relabel (slideAxis σ p t) g) ≤ 0 :=
    Int.le_of_not_gt (fun yes => no ⟨_,b.slide p t,yes⟩)
  have e := total_touch (f := fun t => dot ps f (relabel (slideAxis σ p t) g))
    (g := fun _ => 0) le (by rw [slide_sum b m L,total_const,Int.mul_zero]) (pr.each _ m).pos
  simp only [slide_zero] at e
  exact ne e

theorem permutation_lemma (ex : Exposed ps f) (u : Uses ps f) (pr : Primes ps)
    (m : p ∈ ps) (v : Uses ps g) (L : Lines ps g) (nz : Nonzero g) :
    ∃ σ, Permutes σ ∧ 0 < dot ps f (relabel σ g) := by
  obtain ⟨σ,b,h⟩ := ex.separate (L.exposed pr v nz) u v
  exact orient b pr m L h

end PR034V9
