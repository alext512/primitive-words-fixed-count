import PR034V9.Regroup

/-! The intermediate signed lists. Inside a closed final block a
level of size d exposes all consecutive d-sums. Inside an open final
block every level exposes exactly the same fixed pieces. -/

namespace PR034V9
namespace Branch

variable {T : Labels} {n i j d k : Nat} {e : Branch T n} {x : Seq}

theorem pos (e : Branch T n) : 0 < n :=
  Nat.lt_of_lt_of_le e.shape.hp e.height_le

theorem anchor_lt (e : Branch T n) : e.z.s < n :=
  Nat.lt_of_lt_of_le e.shape.anchor e.height_le

structure Level (e : Branch T n) (d : Nat) : Prop where
  pos : 0 < d
  divides : d ∣ e.z.h

theorem top (e : Branch T n) : Level e e.z.h := ⟨e.shape.hp,Nat.dvd_refl _⟩

theorem Level.height (a : Level e d) : 0 < e.z.h / d := by
  apply Nat.div_pos (Nat.le_of_dvd e.shape.hp a.divides) a.pos

theorem Level.split (a : Level e d) : e.z.h / d * d = e.z.h :=
  Nat.div_mul_cancel a.divides

def widths (e : Branch T n) (d : Nat) : Width :=
  fun i => if e.z.a.mark i then e.js.length else e.z.h / d

def values (e : Branch T n) (d : Nat) (x : Seq) : Portions :=
  fun i j => if e.z.a.mark i then splitAt x e.z.h e.z.s e.js (i*e.js.length+j)
    else block x d e.z.s (i*(e.z.h/d)+j)

def slots (e : Branch T n) (d : Nat) := span (e.widths d) (size e.z.ps)

theorem Level.proper (a : Level e d) : Proper (e.widths d) := by
  intro i
  unfold widths
  split
  · exact e.ordered.pos
  · exact a.height

noncomputable def Level.vector (a : Level e d) (x : Seq) : Seq :=
  pack a.proper (e.values d x)

theorem Level.at_slot (a : Level e d) (x : Seq) (l : j < e.widths d i) :
    a.vector x (span (e.widths d) i+j) = e.values d x i j := pack_at a.proper _ l

theorem Level.length (a : Level e d) : 0 < e.slots d :=
  Nat.lt_of_lt_of_le e.shape.primes.pos (a.proper.lower _)

theorem widths_period (e : Branch T n) (d : Nat) : Period (size e.z.ps) (e.widths d) := by
  intro i
  unfold widths
  rw [e.shape.valid.ocycle]

theorem Level.finer_period (a : Level e d) (cyc : Period n x) :
    Period (size e.z.ps*(e.z.h/d)) (block x d e.z.s) := by
  apply block_period
  rw [Nat.mul_assoc,a.split]
  exact e.shape.length ▸ cyc

theorem Level.cycle (a : Level e d) (cyc : Period n x) :
    Period (e.slots d) (a.vector x) := by
  have openPer : Period (size e.z.ps*e.js.length) (splitAt x e.z.h e.z.s e.js) :=
    e.ordered.partition.period _ (show Period (size e.z.ps*e.z.h) x from e.shape.length ▸ cyc)
  apply pack_period _ (e.widths_period d)
  intro i j _
  unfold values
  rw [e.shape.valid.ocycle,Nat.add_mul,Nat.add_right_comm _ (size e.z.ps * e.js.length),
    openPer,Nat.add_mul,Nat.add_right_comm _ (size e.z.ps * (e.z.h/d)),a.finer_period cyc]

theorem Level.observed (a : Level e d) (x : Seq) (i : Nat)
    (closed : e.z.a.mark (i/(e.z.h/d)) = false) :
    a.vector x (span (e.widths d) (i/(e.z.h/d)) + i%(e.z.h/d)) =
      block x d e.z.s i := by
  rw [a.at_slot _ (by simp [widths,closed,Nat.mod_lt _ a.height]),values,
    if_neg (by simp [closed]),Nat.add_comm (i/(e.z.h/d)*(e.z.h/d)),Nat.mod_add_div']

end Branch

end PR034V9
