import PR034V9.Retain

/-! A structural branch knows no input values. The checks on the
current input involve signs exposed in closed blocks. The next input
is the actual signed weighted output. -/

namespace PR034V9

structure Branch (T : Labels) (n : Nat) where
  z : Stage
  ds : List Nat
  js : List Nat
  shape : Stage.Shape T n z ds
  ordered : Ordered z.h js

namespace Branch
variable {T : Labels} {n : Nat} {x : Seq}

def labels (e : Branch T n) : Labels := e.z.next
def count (e : Branch T n) : Nat := e.z.a.len (size e.z.ps) e.js.length
def test (e : Branch T n) (x : Seq) : Prop := e.z.Check T n e.ds x

noncomputable def emit (e : Branch T n) (x : Seq) : Seq :=
  e.z.a.out e.ordered.pos (splitAt x e.z.h e.z.s e.js)

theorem reduces (e : Branch T n) : e.labels.length < T.length := e.shape.next_shorter

theorem data (e : Branch T n) (cyc : Period n x) :
    Data e.labels e.count (e.emit x) :=
  Plan.output_data e.shape.primes e.shape.valid e.ordered.pos
    (e.ordered.partition.period _ (show Period (size e.z.ps*e.z.h) x from e.shape.length ▸ cyc))

theorem sound (e : Branch T n) (cyc : Period n x)
    (test : e.test x) (ok : Qualifies e.labels e.count (e.emit x)) :
    Qualifies T n x := by
  have a := e.shape
  have g := e.ordered.partition
  have c : Period (size e.z.ps*e.z.h) x := a.length ▸ cyc
  have gate := test.2
  unfold Stage.view at gate
  rw [← g.first] at gate
  have yes := Plan.transfer_sound a.primes a.valid e.ordered.pos
    (g.period e.z.s c) gate ok
  exact Stage.earlier_sound a test.1 (Eq.mp
    (congrArg (fun k => Qualifies e.z.ps k x) a.length.symm) (g.sound c yes))

theorem cover (d : Data T n x) (non : T ≠ []) (ok : Qualifies T n x) :
    ∃ e : Branch T n, e.test x ∧ Qualifies e.labels e.count (e.emit x) := by
  obtain ⟨z,ds,C,q,r⟩ := Stage.route_exists d non ok
  let e : Branch T n :=
    ⟨z,ds,offsets z.h z.s C,r.structural,offsets_ordered r.structural.anchor r.last.selected⟩
  exact ⟨e,⟨r.earlier,r.last.ready.gate⟩,r.out_yes d.cycle⟩

theorem branch_iff (d : Data T n x) (non : T ≠ []) :
    Qualifies T n x ↔ ∃ e : Branch T n, e.test x ∧ Qualifies e.labels e.count (e.emit x) :=
  ⟨cover d non,fun ⟨e,t,k⟩ => e.sound d.cycle t k⟩

end Branch

end PR034V9
