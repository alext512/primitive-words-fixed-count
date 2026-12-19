import PR034V9.Route
import PR034V9.Offsets

/-! The exact subdivision at the other retained cuts. No further
pieces are necessary. If a direction is missed at the selected cut,
every piece offset gives one of the two periods in (4). -/

namespace PR034V9
variable {ps : Labels} {C : List Nat} {h p q s t i d : Nat} {x : Seq}

theorem Period.undo {α : Sort u} {f : Nat → α} (cyc : Period p f) (pos : 0 < p) (c : Nat)
    (per : Period d (fun i => f (i+c))) : Period d f := by
  intro i
  have le : c ≤ i+p*c := Nat.le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_add_left _ _)
  have e := per (i+p*c-c)
  dsimp only at e
  rw [Nat.add_right_comm _ d c,Nat.sub_add_cancel le,Nat.add_right_comm i,
    cyc.multiple,cyc.multiple] at e
  exact e

theorem reach_residue (l : s < h) (r : t < h) :
    ∃ j, j < h ∧ (j+s)%h = t := by
  by_cases a : s ≤ t
  · exact ⟨t-s,by omega,by rw [Nat.sub_add_cancel a,Nat.mod_eq_of_lt r]⟩
  · exact ⟨t+h-s,by omega,by rw [Nat.sub_add_cancel (by omega),Nat.add_mod_right,
      Nat.mod_eq_of_lt r]⟩

def splitAt (x : Seq) (h s : Nat) (js : List Nat) : Seq := pieces x s (gaps h js)

theorem Family.retains (fam : Family ps x h C) (m : s ∈ C)
    (pr : Primes ps) (cyc : Period (size ps*h) x) (mem : p ∈ ps) :
    ¬ Period (step ps p * (offsets h s C).length) (splitAt x h s (offsets h s C)) := by
  have l := fam.bound _ m
  have a := offsets_ordered l m
  obtain ⟨t,b,det⟩ := fam.cover _ mem
  obtain ⟨e,short,hit⟩ := reach_residue l (fam.bound _ b)
  obtain ⟨j,_,eq⟩ := a.reach (j := e) (mem_offsets.mpr ⟨short,by rwa [hit]⟩)
  intro per
  have died := block_period per j
  rw [splitAt,a.partition.window,eq,shift_boundary hit] at died
  exact det ((block_period cyc t).undo pr.pos _ died)

theorem Private.disjoint (own : Private ps x h C s q) (l : s < h) (m : s ∈ C)
    (quiet : Period (step ps p) (block x h s)) (j : Nat)
    (r : j < (offsets h s C).length) :
    let js := offsets h s C
    let y := splitAt x h s js
    Period (step ps p) (block y js.length j) ∨ Period (step ps q) (block y js.length j) := by
  have a := offsets_ordered l m
  have b := (mem_offsets.mp (a.member r)).2
  dsimp only [splitAt]
  rw [a.partition.window,shift_boundary (s := (span (gaps h (offsets h s C)) j + s)%h) rfl]
  by_cases e : (span (gaps h (offsets h s C)) j + s)%h = s
  · rw [e]; exact .inl (quiet.offset _)
  · exact .inr ((own.misses b e).offset _)

namespace Stage
variable {z : Stage} {n : Nat} {T ds : Labels}

theorem Route.out_yes (a : Route T n x z ds C q) (cyc : Period n x) :
    let js := offsets z.h z.s C
    Qualifies z.next (z.a.len (size z.ps) js.length)
      (z.a.out (offsets_ordered a.structural.anchor a.last.selected).pos
        (splitAt x z.h z.s js)) := by
  have h := a.structural
  have l := a.last
  have pr := h.primes
  have c : Period (size z.ps*z.h) x := h.length ▸ cyc
  have ord := offsets_ordered h.anchor l.selected
  let js := offsets z.h z.s C
  have eq : block (splitAt x z.h z.s js) js.length 0 = z.view x := ord.partition.first _ _
  have ready := l.ready
  rw [← eq] at ready
  apply Plan.transfer_cover pr ord.pos (ord.partition.period z.s c) ready
  intro p mem
  rw [ord.partition.first]
  have r := (mem_rem.mp mem).1
  by_cases fail : ¬ Period (step z.ps p) (z.view x)
  · exact .inl fail
  have quiet : Period (step z.ps p) (z.view x) := Classical.byContradiction fail
  rcases l.terminal with ⟨only,_⟩|⟨own,_,one⟩
  · obtain ⟨t,d,k⟩ := l.family.cover _ r
    rw [only _ d] at k
    exact False.elim (k quiet)
  · exact .inr ⟨one,l.family.retains l.selected pr c r,own.disjoint h.anchor l.selected quiet⟩

end Stage

end PR034V9
