import PR034V9.Level

/-! The last map is a diagonal scaling, applied after exposing
the signs of all closed full blocks. -/

namespace PR034V9
namespace Branch

variable {T : Labels} {n i j d k : Nat} {e : Branch T n} {x : Seq}

theorem top_widths (e : Branch T n) : e.widths e.z.h = e.z.a.width e.js.length := by
  funext i
  simp only [widths,Plan.width,Nat.div_self e.shape.hp]

theorem top_count (e : Branch T n) : e.slots e.z.h = e.count := by
  unfold slots
  rw [e.top_widths]
  rfl

def diagonalScale (e : Branch T n) : Grouping (e.slots e.z.h) e.count :=
  ⟨id,rfl,e.top_count.symm,fun _ _ => Nat.lt_succ_self _⟩

noncomputable def scale (e : Branch T n) : Seq :=
  interleave e.top.proper (fun i _ => e.z.a.w i)

theorem scale_live (e : Branch T n) (k : Nat) : e.scale k ≠ 0 := by
  obtain ⟨i,j,l,rfl⟩ := e.top.proper.locate k
  rw [scale,interleave_at _ _ l]
  exact e.shape.valid.nz _

theorem emit_at (e : Branch T n) (x : Seq) (i j : Nat) (l : j < e.widths e.z.h i) :
    e.emit x (span (e.widths e.z.h) i+j) = e.values e.z.h x i j * e.z.a.w i := by
  have t := e.ordered.partition.first x e.z.s
  unfold emit Plan.out
  rw [e.top_widths] at l ⊢
  rw [pack_at _ _ l]
  cases h : e.z.a.mark i with
  | true => simp only [Plan.part,values,h,if_true]
  | false =>
    have : j = 0 := by simpa [Plan.width,h] using l
    subst j
    simp only [Plan.part,values,h,Bool.false_eq_true,if_false,splitAt,t,
      Nat.div_self e.shape.hp,Nat.mul_one,Nat.add_zero]

theorem scale_eq (e : Branch T n) (cyc : Period n x) :
    e.diagonalScale.apply e.scale (e.top.vector x) = e.emit x := by
  apply Grouping.eq_out _ _ (e.data cyc).pos (e.data cyc).cycle
  intro k _
  obtain ⟨i,j,l,rfl⟩ := e.top.proper.locate k
  simp only [diagonalScale,id_eq,Nat.add_sub_cancel_left,win_one,e.top.at_slot _ l,
    e.emit_at x i j l,scale,interleave_at _ _ l]

theorem scaled {F : ClassOf} {P : Test} (laws : Laws F) (e : Branch T n)
    (out : F e.count P) :
    Along F n (e.slots e.z.h) e.top.vector (fun x => P (e.emit x)) := by
  have cp := e.z.a.len_pos e.shape.primes.pos e.ordered.pos
  exact ⟨_,laws.pull e.top.length cp out e.diagonalScale e.scale (fun i _ => e.scale_live i),
    fun _ c => by rw [e.scale_eq c]⟩

end Branch

end PR034V9
