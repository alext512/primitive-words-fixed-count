import PR034V9.Cuts
import PR034V9.Marks

/-! The mixed difference (4) and retention of a missed direction.
The same proof works with any positive piece count per block and
any nonnegative shifts measured in whole blocks. -/

namespace PR034V9
variable {b m p q s : Nat} {y : Seq} {ps : Labels} {o : Mask}

theorem Period.delta {n : Nat} (a : Period n y) (d : Nat) :
    Period n (delta y d) := by
  intro i
  simp only [PR034V9.delta,a i,a (i+d),Nat.add_right_comm i n d]

theorem win_difference (y : Seq) (i n d : Nat) :
    win (delta y d) i n = win y (i+d) n - win y i n := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    rw [win,ih,win_succ y (i+d),win_succ y i,delta,Nat.add_right_comm i n d]
    omega

theorem block_difference (y : Seq) (m s p : Nat) :
    block (delta y (p*m)) m s = delta (block y m s) p := by
  funext i
  rw [block,win_difference,delta,block,block,Nat.add_mul,Nat.add_right_comm (i*m) s (p*m)]

theorem mixed (cyc : Period (b*m) y) (bp : 0 < b) (mp : 0 < m)
    (disjoint : ∀ s, s < m → Period p (block y m s) ∨ Period q (block y m s)) :
    Period (q*m) (delta y (p*m)) := by
  apply all_cuts (cyc.delta _) (Nat.mul_pos bp mp) mp
  intro s l
  rw [block_difference]
  rcases disjoint _ l with a|a
  · intro i
    simp only [delta,a (i+q),a i,Int.sub_self]
  · exact a.delta _

theorem mixed_zero (cyc : Period (b*m) y) (bp : 0 < b) (mp : 0 < m)
    (disjoint : ∀ s, s < m → Period p (block y m s) ∨ Period q (block y m s)) (i : Nat) :
    y (i+q*m+p*m) - y (i+q*m) - y (i+p*m) + y i = 0 := by
  have t := mixed cyc bp mp disjoint i
  unfold delta at t
  omega

theorem retain_open (one : OnePer ps q o) (mp : 0 < m)
    (recurs : Period (step ps q*m) (delta y (p*m))) (miss : ¬ Period (p*m) y) :
    ∃ i j, j < m ∧ o i = true ∧ y (i*m+j) ≠ y ((i+p)*m+j) := by
  obtain ⟨k,ne⟩ : ∃ k, y (k+p*m) ≠ y k :=
    Classical.byContradiction (fun h => miss
      (fun i => Classical.byContradiction (fun d => h ⟨i,d⟩)))
  obtain ⟨t,_,hit,_⟩ := one (k/m)
  refine ⟨_,k%m,Nat.mod_lt _ mp,hit,?_⟩
  have eq : (k/m+t*step ps q)*m + k%m = k + (step ps q*m)*t := by
    rw [Nat.add_mul,Nat.add_right_comm,Nat.add_comm (k/m*m),Nat.mod_add_div',
      Nat.mul_assoc t,Nat.mul_comm t]
  have r := recurs.multiple t k
  unfold delta at r
  rw [Nat.add_mul (k/m+t*step ps q) p,Nat.add_right_comm _ (p*m) (k%m),eq]
  omega

end PR034V9
