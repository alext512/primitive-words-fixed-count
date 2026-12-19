import PR034V9.Detection
import PR034V9.Shuffle

/-! A coprime stride permutes the residues. For the sum identity
the sum over a complete orbit is invariant under two coprime
translations of its start, hence constant. -/

namespace PR034V9
variable {p d : Nat} {s : Seq} {ps : Labels} {f : Table}

theorem stride_sum (pos : 0 < p) (cop : Nat.Coprime p d) (cyc : Period p s) (a : Nat) :
    total p (fun t => s (a+t*d)) = total p s := by
  let G := fun i => total p (fun t => s (i+t*d))
  have one : Period p G := by
    intro i
    exact total_ext (fun t _ => by rw [Nat.add_right_comm,cyc])
  have two : Period d G := by
    intro i
    have r : Period p (fun t => s (i+t*d)) := by
      intro t
      dsimp only
      rw [Nat.add_mul,← Nat.add_assoc,cyc.multiple d]
    exact (total_ext (g := fun t => s (i+(t+1)*d))
      (fun t _ => by dsimp only; rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_right_comm i d])).trans
        (total_shift r 1)
  have e : total p G = (p : Int)*G a :=
    (total_ext (g := fun _ => G a) (fun _ _ => one.constant two cop _ a)).trans
      (total_const _ _)
  have e' : total p G = (p : Int)*total p s := by
    unfold G
    rw [total_comm p p (fun i t => s (i+t*d))]
    exact (total_ext (g := fun _ => total p s)
      (fun _ _ => total_shift cyc _)).trans (total_const _ _)
  exact Int.eq_of_mul_eq_mul_left (by omega : (p : Int) ≠ 0) (e.symm.trans e')

theorem stride_index (pos : 0 < p) (cop : Nat.Coprime p d) (a : Nat) :
    Index p (fun t => (a+t*d)%p) := by
  refine ⟨fun _ _ => Nat.mod_lt _ pos,?_⟩
  intro f
  have cyc : Period p (fun i => f (i%p)) := by intro i; simp
  exact (stride_sum pos cop cyc a).trans
    (total_ext (fun _ l => by rw [Nat.mod_eq_of_lt l]))

theorem orbit_index (pr : Primes ps) (m : p ∈ ps) (i : Nat) :
    Index p (fun t => (i+t*step ps p)%p) :=
  stride_index (pr.each _ m).pos (step_coprime pr m) i

theorem orbit_sum (pr : Primes ps) (m : p ∈ ps) (u : Uses ps f) (i : Nat) :
    total p (fun t => readBox f (i+t*step ps p)) = axis p f (diag i) := by
  have cyc : Period p (fun j => f (put (diag i) p j)) := by
    intro j
    apply u
    intro r _
    by_cases h : r = p
    · simp [h]
    · simp only [put_there h]
  exact (total_ext (g := fun t => f (put (diag i) p (i+t*step ps p)))
    (fun t _ => shift_read pr m u i t)).trans
      (stride_sum (pr.each _ m).pos (step_coprime pr m) cyc i)

theorem total_product (m n : Nat) (s : Seq) :
    total (m*n) s = total n (fun j => total m (fun i => s (j+i*n))) := by
  induction m with
  | zero => simp [total_const]
  | succ m ih =>
    rw [Nat.succ_mul,total_join,ih]
    simp only [total_step m,total_add]
    exact congrArg (fun z => _ + z) (total_ext (fun j _ => by rw [Nat.add_comm]))

theorem total_box (pr : Primes ps) (u : Uses ps f) :
    total (size ps) (readBox f) = vol ps f := by
  induction ps generalizing f with
  | nil => exact total_one _
  | cons p ps ih =>
    rw [size,total_product,vol]
    have eq (j : Nat) : total p (fun i => readBox f (j+i*size ps)) =
        total p (fun i => readBox (face p i f) j) := by
      have t := orbit_sum pr List.mem_cons_self u j
      rw [step_eq pr List.mem_cons_self,List.erase_cons_head] at t
      exact t
    rw [total_ext (fun j _ => eq j),total_comm (size ps) p]
    exact total_ext (fun i _ => ih pr.tail (u.tail_face i))

theorem dot_box {g : Table} (pr : Primes ps) (u : Uses ps f) (v : Uses ps g) :
    total (size ps) (fun i => readBox f i * readBox g i) = dot ps f g :=
  total_box (f := fun x => f x * g x) pr
    (fun _ _ h => by dsimp only; rw [u h,v h])

end PR034V9
