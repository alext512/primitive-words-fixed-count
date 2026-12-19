import PR034V9.Prune

/-! The earlier sign comparisons are on levels aligned with the
final boundary. Both ends of a pair must belong to closed blocks.
The interval of length d is indexed in the finer grid. -/

namespace PR034V9

def Probe (n h s d p : Nat) (o : Mask) (x : Seq) : Prop :=
  p ∣ n/d ∧
  ∃ i, i < n/d ∧ o (i/(h/d)) = false ∧ o ((i+n/d/p)/(h/d)) = false ∧
    signs (block x d s) i ≠ signs (block x d s) (i+n/d/p)

def CanFit (qs : Labels) (q : Nat) (o : Mask) : Prop :=
  o = Shut ∨ (3 ≤ q ∧ OnePer qs q o)

variable {ps qs : Labels} {n h s d u p q L : Nat} {x : Seq} {o : Mask}

theorem probe_sound (div : d ∣ n) (yes : Probe n h s d p o x) :
    ¬ Period (n/p) x := by
  obtain ⟨r,i,_,_,_,ne⟩ := yes
  intro per
  have eq : n/p = n/d/p*d := by
    calc
      n/p = (d*(n/d))/p := congrArg (· / p) (Nat.mul_div_cancel' div).symm
      _ = _ := by rw [Nat.mul_div_assoc _ r,Nat.mul_comm]
  rw [eq] at per
  exact ne ((block_period per s).signs i).symm

theorem shift_boundary (eq : u%d = s) (x : Seq) :
    block x d u = fun i => block x d s (i+u/d) := by
  funext i
  unfold block
  have t := Nat.mod_add_div' u d
  rw [Nat.add_mul,Nat.add_assoc (i*d),Nat.add_comm (u/d*d),← eq,t]

theorem fit_indices (lp : 0 < L) (hp : 0 < h) (oc : Period (size qs) o)
    (fit : CanFit qs q o) (v : Seq) (cyc : Period h v)
    (eq : h = size qs*L) (miss : ¬ Period p v)
    (quiet : Period (step qs q*L) v) :
    ∃ i, i < h ∧ o (i/L) = false ∧ o ((i+p)/L) = false ∧ v i ≠ v (i+p) := by
  obtain ⟨j,l,diff⟩ := cyc.bounded hp miss
  rcases fit with shut|⟨three,one⟩
  · exact ⟨j,l,by rw [shut]; rfl,by rw [shut]; rfl,diff⟩
  obtain ⟨t,_,a,b⟩ := one.fit three (j/L) ((j+p)/L)
  let i := j + t*(step qs q*L)
  have f : Period h (fun k => o (k/L)) := by
    intro k
    dsimp only
    rw [eq,Nat.add_mul_div_right _ _ lp,oc]
  have first : o (i/L) = false := by
    unfold i
    rw [← Nat.mul_assoc,Nat.add_mul_div_right _ _ lp]
    exact a
  have second : o ((i+p)/L) = false := by
    unfold i
    rw [Nat.add_right_comm,← Nat.mul_assoc,Nat.add_mul_div_right _ _ lp]
    exact b
  have n : v i ≠ v (i+p) := by
    unfold i
    rw [Nat.mul_comm t,Nat.add_right_comm j _ p,quiet.multiple,quiet.multiple]
    exact diff
  refine ⟨i%h,Nat.mod_lt _ hp,?_,?_,?_⟩
  · exact (f.modulo i).trans first
  · exact ((f.offset p).modulo i).trans second
  · rw [cyc.modulo,show v (i%h+p) = v (i+p) from (cyc.offset p).modulo i]
    exact n

theorem fit_probe (pr : Primes ps) (cyc : Period (size ps*d) x) (dp : 0 < d)
    (old : u%d = s) (r : p ∈ ps) (m : q ∈ qs) (div : d ∣ h)
    (eq : size ps*d = size qs*h) (oc : Period (size qs) o) (fit : CanFit qs q o)
    (miss : ¬ Period (step ps p) (signs (block x d s)))
    (quiet : Period (step ps q) (signs (block x d s))) :
    Probe (size ps*d) h u d p o x := by
  obtain ⟨L,rfl⟩ := div
  rw [Nat.mul_comm d L] at eq ⊢
  rw [← Nat.mul_assoc] at eq
  have scale := Nat.mul_right_cancel dp eq
  have lp : 0 < L := by
    cases L with
    | zero => have := pr.pos; simp [scale] at this
    | succ _ => omega
  have c := (block_period cyc s).signs
  have e : signs (block x d u) = (fun i => signs (block x d s) (i+u/d)) := by
    rw [shift_boundary old]; rfl
  have no : ¬ Period (step ps p) (signs (block x d u)) := by
    rw [e]
    intro bad
    obtain ⟨j,_,diff⟩ := c.bounded pr.pos miss
    let i := j+size ps*(u/d)-u/d
    have le : u/d ≤ j+size ps*(u/d) :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ pr.pos) (Nat.le_add_left _ _)
    have h' : i+u/d = j+size ps*(u/d) := Nat.sub_add_cancel le
    have b := bad i
    dsimp only at b
    rw [Nat.add_right_comm,h',Nat.add_right_comm j,c.multiple,c.multiple] at b
    exact diff b.symm
  have y : Period (step qs q*L) (signs (block x d u)) := by
    rw [e,← step_coarser scale m]
    exact quiet.offset _
  unfold Probe
  rw [Nat.mul_div_cancel _ dp,Nat.mul_div_cancel _ dp]
  exact ⟨mem_divides r,fit_indices lp pr.pos oc fit _ (block_period cyc u).signs scale no y⟩

end PR034V9
