import PR034V9.Stride
import PR034V9.Choose

/-! A finite menu needs a bound on the negative entries too. Use
the zero sum in a q-line and the upper bound on the other entries.
The simpler tensor for a single boundary has a product bound. -/

namespace PR034V9
variable {ps ss : Labels} {p q : Nat} {f : Seq} {w : Table} {K : Int}

def budget (ps : Labels) : Nat := size ps * (48 + 4*size ps)

theorem Primes.budget_pos (pr : Primes ps) : 0 < budget ps :=
  Nat.mul_pos pr.pos (by omega)

theorem size_mono (pr : Primes ps) (d : Primes ss) (sub : ss ⊆ ps) :
    size ss ≤ size ps := Nat.le_of_dvd pr.pos (d.size_dvd sub)

theorem tensor_bound (pr : Primes ps) (x : Point) :
    (tensor ps x).natAbs ≤ size ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [tensor,size,Int.natAbs_mul]
    refine Nat.mul_le_mul ?_ (ih pr.tail)
    have := pr.head.two
    unfold factor
    split <;> omega

theorem tensor_budget (pr : Primes ps) (d : Primes ss) (sub : ss ⊆ ps)
    (σ : MapAxes) (x : Point) : (relabel σ (tensor ss) x).natAbs ≤ budget ps :=
  Nat.le_trans (tensor_bound d _) (Nat.le_trans (size_mono pr d sub)
    (Nat.le_mul_of_pos_right _ (by omega)))

theorem lower_limit (kp : 0 < K) (s : total p f = 0)
    (upper : ∀ i, i < p → f i ≤ K) (i : Nat) (l : i < p) :
    (f i).natAbs ≤ p*K.natAbs := by
  let g : Seq := fun j => K + (if j = i then f i else 0)
  have e : total p g = (p : Int)*K + f i := by
    unfold g
    rw [total_add,total_const,total_spike l]
  have le : total p f ≤ total p g := by
    apply total_le
    intro j h
    unfold g
    split
    next t => subst j; omega
    next => have := upper j h; omega
  have t := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ p by omega) (Int.le_of_lt kp)
  rw [Int.one_mul] at t
  have : ((p*K.natAbs : Nat) : Int) = (p : Int)*K := by
    rw [Int.natCast_mul,show (K.natAbs : Int) = K by omega]
  have := upper i l
  omega

theorem peak_budget (pr : Primes ps) (d : Primes ss) (sub : ss ⊆ ps)
    (m : q ∈ ss) (wts : Weights ss w) (pk : Peak q K w)
    (kp : 0 < K) (cap : K ≤ 48 + 4*(q : Int)) (x : Point) :
    (w x).natAbs ≤ budget ps := by
  have h := lower_limit kp (wts.lines _ m x) (fun _ _ => pk.1 _)
    (x q % q) (Nat.mod_lt _ (d.each _ m).pos)
  rw [wts.localize.modulo] at h
  have le := Nat.le_of_dvd pr.pos (mem_divides (sub m))
  exact Nat.le_trans h (Nat.mul_le_mul le (by omega))

end PR034V9
