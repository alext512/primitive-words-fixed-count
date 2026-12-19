import PR034V9.Active
import PR034V9.Weight

/-! Drop an axis if summing over it still leaves q active.
When none can be dropped, every contrast in q has zero line
sums on all remaining axes. -/

namespace PR034V9
variable {ps qs : Labels} {p q i j : Nat} {f : Table}

theorem axis_active (h : Active q (axis p f)) (ne : q ≠ p) : Active q f := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,b,l,r,x,d⟩ := h
  apply d
  unfold face axis
  apply total_ext
  intro i _
  rw [put_comm ne,put_comm ne x b,no_change no l r]

theorem inactive_discard (u : Uses ps f) (pos : 0 < p) (h : Active q f)
    (miss : ¬ Active p f) : Active q (axis p f) := by
  obtain ⟨a,b,l,r,x,d⟩ := h
  refine ⟨a,b,l,r,x,?_⟩
  unfold face
  rw [Axis_fixed u miss,Axis_fixed u miss]
  exact fun e => d (Int.eq_of_mul_eq_mul_left (by omega : (p : Int) ≠ 0) e)

theorem exposed_at_stop (pr : Primes (q::ps)) (u : Uses (q::ps) f) (h : Active q f)
    (stop : ∀ p ∈ ps, ¬ Active q (axis p f)) : Exposed (q::ps) f := by
  obtain ⟨a,b,l,r,ne,k⟩ := h.indices
  have bal : Lines ps (gap q a b f) := by
    intro p m x
    have d : p ≠ q := fun e => pr.fresh (e ▸ m)
    rw [axis_gap d,gap,face,face,no_change (stop _ m) l r,Int.sub_self]
  exact ⟨a,b,l,r,ne,bal.exposed pr.tail (u.tail_gap a b) k⟩

/-- The selected support comes with a table giving exactly the
same correlation as the original input against every local test. -/
structure Projection (ps : Labels) (q : Nat) (f : Table) (ss : Labels) (g : Table) : Prop where
  primes : Primes ss
  sub : ss ⊆ ps
  hit : q ∈ ss
  active : ∀ p ∈ ss, Active p f
  uses : Uses ss g
  exposed : Exposed ss g
  agree : ∀ w, Uses ss w → dot ps f w = dot ss g w

theorem choose_projection (pr : Primes ps) (u : Uses ps f) (h : Active q f) :
    ∃ ss g, Projection ps q f ss g := by
  generalize eq : ps.length = n
  induction n using Nat.strongRecOn generalizing ps f with
  | ind n ih =>
    subst n
    have mem := h.member u
    by_cases rem : ∃ p ∈ ps, p ≠ q ∧ Active q (axis p f)
    · obtain ⟨p,m,ne,yes⟩ := rem
      have e := List.perm_cons_erase m
      have tail := pr.perm e
      have shorter : (ps.erase p).length < ps.length := by
        have := e.length_eq
        simp only [List.length_cons] at this
        omega
      obtain ⟨ss,g,d⟩ := ih _ shorter tail.tail (u.enlarge e.subset).tail_axis yes rfl
      refine ⟨ss,g,d.primes,fun _ k => List.mem_of_mem_erase (d.sub k),d.hit,?_,
        d.uses,d.exposed,?_⟩
      · intro r k
        exact axis_active (d.active _ k) (fun a => tail.fresh (a ▸ d.sub k))
      · intro w hw
        rw [dot_perm e,dot_axis (hw.enlarge d.sub) tail.fresh,d.agree _ hw]
    · have e := List.perm_cons_erase mem
      have d := pr.perm e
      have a := u.enlarge e.subset
      have stop (p : Nat) (m : p ∈ ps.erase q) : ¬ Active q (axis p f) :=
        fun yes => rem ⟨p,List.mem_of_mem_erase m,fun t => d.fresh (t ▸ m),yes⟩
      refine ⟨q::ps.erase q,f,d,e.symm.subset,List.mem_cons_self,?_,a,
        exposed_at_stop d a h stop,fun w _ => dot_perm e _ w⟩
      intro p mp
      rcases List.mem_cons.mp mp with rfl|m
      · exact h
      · exact Classical.byContradiction (fun no =>
          stop p m (inactive_discard u (d.tail.each p m).pos h no))

end PR034V9
