import PR034V9.Discard
import PR034V9.Orient

/-! Positive correlation on a selected support of detected axes.
The one-boundary case has its own seed without a peak constraint. -/

namespace PR034V9

def factor (p i : Nat) : Int := (if i%p = 0 then (p : Int) else 0) - 1
def tensor : Labels → Table
  | [] => fun _ => 1
  | p::ps => fun x => factor p (x p) * tensor ps x

variable {ps ss : Labels} {p q l : Nat} {f g w : Table}

theorem factor_balanced (pr : Prime p) : total p (factor p) = 0 := by
  have e : total p (factor p) =
      total p (fun i => (if i = 0 then (p : Int) else 0) - 1) :=
    total_ext (fun _ h => by simp [factor,Nat.mod_eq_of_lt h])
  rw [e,total_sub,total_spike pr.pos,total_const,Int.mul_one,Int.sub_self]

theorem tensor_weights (pr : Primes ps) : Weights ps (tensor ps) := by
  induction ps with
  | nil => exact ⟨fun _ _ _ => rfl,(by intro p m; cases m),fun _ => by exact Int.one_ne_zero⟩
  | cons p ps ih =>
    have w := ih pr.tail
    constructor
    · intro x y h
      simp only [tensor,w.localize (h.restrict (fun _ m => List.mem_cons_of_mem _ m))]
      unfold factor
      rw [h p List.mem_cons_self]
    · intro r m x
      unfold axis
      rcases List.mem_cons.mp m with rfl|a
      · simp only [tensor,put_here,w.localize.skip pr.fresh,total_right,
          factor_balanced pr.head,Int.zero_mul]
      · have d : p ≠ r := fun t => pr.fresh (t.symm ▸ a)
        have eq := w.lines _ a x
        unfold axis at eq
        simp only [tensor,put_there d,total_left,eq,Int.mul_zero]
    · intro x
      rw [tensor]
      apply Int.mul_ne_zero _ (w.live x)
      have := pr.head.two
      unfold factor
      split <;> omega

theorem Projection.positive (d : Projection ps q f ss g) (wts : Weights ss w) :
    ∃ σ, Permutes σ ∧ 0 < dot ps f (relabel σ w) := by
  obtain ⟨σ,b,h⟩ := permutation_lemma d.exposed d.uses d.primes d.hit
    wts.localize wts.lines ⟨origin,wts.live origin⟩
  exact ⟨σ,b,by rwa [d.agree _ (wts.localize.relabel _)]⟩

structure Chosen (ps : Labels) (q : Nat) (f : Table) (ss : Labels) (w : Table) : Prop where
  primes : Primes ss
  sub : ss ⊆ ps
  hit : q ∈ ss
  active : ∀ p ∈ ss, Active p f
  weights : Weights ss w
  pos : 0 < dot ps f w

theorem choose_plain (pr : Primes ps) (u : Uses ps f) (h : Active q f) :
    ∃ ss σ, Permutes σ ∧ Chosen ps q f ss (relabel σ (tensor ss)) := by
  obtain ⟨ss,g,d⟩ := choose_projection pr u h
  have w := tensor_weights d.primes
  obtain ⟨σ,b,k⟩ := d.positive w
  exact ⟨ss,σ,b,d.primes,d.sub,d.hit,d.active,w.relabel b,k⟩

theorem choose_peak (pr : Primes ps) (u : Uses ps f) (h : Active q f)
    (small : Prime l) (lt : l < q) (absent : ¬ Active l f) :
    ∃ ss w K, Chosen ps q f ss w ∧ 0 < K ∧ K ≤ 48 + 4*(q : Int) ∧ Peak q K w := by
  obtain ⟨ss,g,d⟩ := choose_projection pr u h
  obtain ⟨K,w,hk,bd,wts,high⟩ :=
    weight_lemma d.primes d.hit small lt (fun m => absent (d.active _ m))
  obtain ⟨σ,b,k⟩ := d.positive wts
  exact ⟨ss,_,K,⟨d.primes,d.sub,d.hit,d.active,wts.relabel b,k⟩,hk,bd,high.relabel b⟩

end PR034V9
