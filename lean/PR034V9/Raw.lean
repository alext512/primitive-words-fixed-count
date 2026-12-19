import PR034V9.Level

/-! The first available level is obtained by a single consecutive
grouping after rotating by the final cut. -/

namespace PR034V9
namespace Branch
variable {T : Labels} {n i j d k : Nat} {e : Branch T n} {x : Seq}

def Level.raw (a : Level e d) : Refinement (e.widths d) (unitWidth e.z.h) where
  coarse := a.proper
  fine := fun _ => e.shape.hp
  inner := fun i j => if e.z.a.mark i then span (gaps e.z.h e.js) j else j*d
  start := fun i => by simp [span]
  stop := by
    intro i
    cases t : e.z.a.mark i <;> simp [widths,t,unitWidth,a.split,e.ordered.partition.whole]
  grow := by
    intro i j _
    cases t : e.z.a.mark i with
    | false =>
      simp only [Bool.false_eq_true,if_false,Nat.succ_mul]
      exact Nat.lt_add_of_pos_right a.pos
    | true =>
      simp only [if_true,span_step]
      exact Nat.lt_add_of_pos_right (e.ordered.partition.proper j)

theorem Level.raw_eq (a : Level e d) (x : Seq) (i j : Nat) :
    e.values d x i j =
      win (rot e.z.s x) (span (unitWidth e.z.h) i + a.raw.inner i j)
        (a.raw.inner i (j+1) - a.raw.inner i j) := by
  unfold rot
  rw [unit_span,win_shift]
  cases t : e.z.a.mark i with
  | false =>
    simp only [values,t,Bool.false_eq_true,if_false,raw,block,Nat.succ_mul,
      Nat.add_sub_cancel_left,Nat.add_mul,Nat.mul_assoc,a.split]
  | true =>
    have g := e.ordered.partition
    have pos := g.repeats.multiple i
    rw [Nat.mul_comm] at pos
    simp only [values,t,if_true,raw,splitAt,pieces,span_step,Nat.add_sub_cancel_left]
    rw [Nat.add_comm (i*e.js.length),g.shift,pos,Nat.add_comm (span _ j)]

theorem Level.from_raw (a : Level e d) (cyc : Period n x) :
    (a.raw.grouping (size e.z.ps)).apply ones (rot e.z.s x) = a.vector x :=
  a.raw.equation e.shape.primes.pos _ _ (a.cycle cyc)
    (fun i j l => (a.at_slot _ l).trans (a.raw_eq x i j))

theorem Level.to_initial {F : ClassOf} {P : Test} (a : Level e d) (laws : Laws F)
    (good : Along F n (e.slots d) a.vector P) : F n P := by
  have eq : span (unitWidth e.z.h) (size e.z.ps) = n := by
    rw [unit_span]; exact e.shape.length.symm
  have next := good.pull (Z := rot e.z.s) laws (show 0 < span (unitWidth e.z.h) (size e.z.ps)
    from Nat.lt_of_lt_of_eq e.pos eq.symm) a.length (a.raw.grouping _) ones (fun i _ => trivial_weight i)
      (fun _ c => a.from_raw c)
  have init : Along F n n (rot e.z.s) P :=
    Eq.mp (congrArg (fun m => Along F n m (rot e.z.s) P) eq) next
  exact init.start laws e.pos e.anchor_lt

end Branch

end PR034V9
