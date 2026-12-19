import PR034V9.Pack
import PR034V9.Data

/-! A repeated partition of a block of width h into m nonempty
pieces. The resulting signed list has length b*m, and every window
of m consecutive pieces is one h-block at the corresponding offset. -/

namespace PR034V9

structure Partition (h m : Nat) (g : Width) : Prop where
  count : 0 < m
  proper : Proper g
  repeats : Period m g
  whole : span g m = h

def pieces (x : Seq) (s : Nat) (g : Width) : Seq :=
  fun i => win x (span g i + s) (g i)

variable {h m n s d p b : Nat} {g : Width} {x : Seq}

theorem piece_run (x : Seq) (s : Nat) (g : Width) (j r : Nat) :
    win (pieces x s g) j r = win x (span g j+s) (span g (j+r) - span g j) := by
  induction r with
  | zero => simp [win]
  | succ r ih =>
    have le := span_mono g (show j ≤ j+r by omega)
    have eq : span g (j+r+1) - span g j =
        span g (j+r) - span g j + g (j+r) := by rw [span_step]; omega
    rw [win,ih,Nat.add_succ,eq,win_join,pieces,
      show span g j + s + (span g (j+r) - span g j) = span g (j+r)+s by omega]

theorem Partition.shift (a : Partition h m g) (i p : Nat) :
    span g (i+p*m) = span g i + p*h := by
  have t := a.repeats.multiple p
  rw [Nat.mul_comm m p] at t
  rw [t.span_add,a.repeats.span_mul,a.whole]

theorem Partition.window (a : Partition h m g) (x : Seq) (s j : Nat) :
    block (pieces x s g) m j = block x h (span g j+s) := by
  funext i
  rw [block,piece_run,a.repeats.span_add,a.whole,Nat.add_sub_cancel_left,block,
    Nat.add_comm (i*m),a.shift,Nat.add_comm (span g j),Nat.add_assoc]

theorem Partition.first (a : Partition h m g) (x : Seq) (s : Nat) :
    block (pieces x s g) m 0 = block x h s := by
  rw [a.window,span,Nat.zero_add]

theorem Partition.period (a : Partition h m g) (s : Nat) (e : Period (p*h) x) :
    Period (p*m) (pieces x s g) := by
  have k := a.repeats.multiple p
  rw [Nat.mul_comm m p] at k
  intro i
  unfold pieces
  rw [a.shift,k,Nat.add_right_comm]
  exact e.window _ _

theorem Partition.sum (a : Partition h m g) (s : Nat) (cyc : Period (b*h) x) :
    total (b*m) (pieces x s g) = total (b*h) x := by
  rw [← block_total (a.period s cyc) 0,a.first,block_total cyc]

theorem Partition.sound (a : Partition h m g) {ps : Labels}
    (cyc : Period (size ps*h) x) (ok : Qualifies ps (size ps*m) (pieces x s g)) :
    Qualifies ps (size ps*h) x := by
  refine ⟨by rw [← a.sum s cyc]; exact ok.1,fun p l per => ?_⟩
  apply ok.2 p l
  rw [step_scale l] at per ⊢
  exact a.period _ per

end PR034V9
