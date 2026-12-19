import PR034V9.Cuts
import PR034V9.CRT

/-! The exact signed target on cycles of arbitrary positive length.
There is no squarefreeness restriction on the input length. -/

namespace PR034V9

structure Data (ps : Labels) (n : Nat) (x : Seq) : Prop where
  primes : Primes ps
  pos : 0 < n
  divides : ∀ p ∈ ps, p ∣ n
  cycle : Period n x

def Qualifies (ps : Labels) (n : Nat) (x : Seq) : Prop :=
  0 < total n x ∧ ∀ p ∈ ps, ¬ Period (n/p) x

variable {ps qs : Labels} {n p s b h k : Nat} {x : Seq}

theorem Data.restrict (d : Data ps n x) (q : Primes qs) (sub : qs ⊆ ps) :
    Data qs n x := ⟨q,d.pos,fun _ m => d.divides _ (sub m),d.cycle⟩

theorem Data.scale (d : Data ps n x) : ∃ h, 0 < h ∧ n = size ps * h := by
  obtain ⟨h,rfl⟩ := d.primes.prod_dvd d.divides
  exact ⟨h,(by cases h with | zero => have := d.pos; simp at this | succ _ => omega),rfl⟩

theorem block_window (x : Seq) (h s i k : Nat) :
    win (block x h s) i k = win x (i*h+s) (k*h) := by
  induction k with
  | zero => simp [win]
  | succ k ih =>
    rw [win,ih,Nat.succ_mul,win_join,block,Nat.add_mul,Nat.add_right_comm (i*h) s]

theorem block_compose (x : Seq) (h s k t : Nat) :
    block (block x h s) k t = block x (k*h) (t*h+s) := by
  funext i
  rw [block,block_window,block,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem block_total (cyc : Period (b*h) x) (s : Nat) :
    total b (block x h s) = total (b*h) x := by
  rw [total,block_window,Nat.zero_mul,Nat.zero_add,cyc.rotate]
  rfl

theorem block_qualifies (d : Data ps n x) (eq : n = size ps*h)
    (yes : Qualifies ps (size ps) (block x h s)) : Qualifies ps n x := by
  subst n
  refine ⟨by rw [← block_total d.cycle s]; exact yes.1,fun p m hp => ?_⟩
  rw [step_scale m] at hp
  exact yes.2 p m (block_period hp s)

theorem signs_step {v : Seq} (m : p ∈ ps) (eq : n = size ps*h)
    (vdef : v = block x h s) (ne : ¬ Period (step ps p) v) :
    ¬ Period (n/p) x := by
  subst n v
  rw [step_scale m]
  exact fun hp => ne (block_period hp s)

end PR034V9
