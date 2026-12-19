import PR034V9.Data
import PR034V9.Output

/-! Theorem 2 at the terminal stage. A valid plan gives a strictly
smaller instance on the concatenated output. Its acceptance implies
all requirements on the piece list. A covering plan preserves all
remaining failures, including those missed by the full sums. -/

namespace PR034V9
namespace Plan
variable {ps : Labels} {m q p : Nat} {y : Seq} {a : Plan}

theorem output_data (pr : Primes ps) (h : Valid ps a) (mp : 0 < m)
    (cyc : Period (size ps*m) y) :
    Data (Rem ps a.chosen) (a.len (size ps) m) (a.out mp y) :=
  ⟨pr.rem _,a.len_pos pr.pos mp,fun _ r => ⟨_,valid_length h pr r m⟩,
    out_period h.ocycle h.wcycle mp cyc⟩

theorem transfer_sound (pr : Primes ps) (h : Valid ps a) (mp : 0 < m)
    (cyc : Period (size ps*m) y) (gate : Gate ps a (block y m 0))
    (ok : Qualifies (Rem ps a.chosen) (a.len (size ps) m) (a.out mp y)) :
    Qualifies ps (size ps*m) y := by
  obtain ⟨pos,rest⟩ := ok
  rw [out_sum] at pos
  obtain ⟨positive,chosen⟩ := gate_sound pr h gate pos
  rw [block_total cyc] at positive
  refine ⟨positive,fun p mem hp => ?_⟩
  rw [step_scale mem] at hp
  by_cases inside : p ∈ a.chosen
  · exact chosen p inside (block_period hp 0)
  have r := mem_rem.mpr ⟨mem,inside⟩
  apply rest p r
  rw [valid_shift h pr r]
  exact out_period (h.ostep pr r) (h.wstep pr r) mp hp

theorem transfer_cover (pr : Primes ps) (mp : 0 < m) (cyc : Period (size ps*m) y)
    (ready : Ready ps q (block y m 0) a)
    (seen : ∀ p ∈ Rem ps a.chosen, ¬ Period (step ps p) (block y m 0) ∨
      (OnePer ps q a.mark ∧ ¬ Period (step ps p*m) y ∧
        ∀ s, s < m → Period (step ps p) (block y m s) ∨ Period (step ps q) (block y m s))) :
    Qualifies (Rem ps a.chosen) (a.len (size ps) m) (a.out mp y) := by
  refine ⟨by rw [out_sum]; exact ready.pos,fun p r hp => ?_⟩
  have h := ready.valid
  rw [valid_shift h pr r] at hp
  obtain ⟨per,eq⟩ := out_reflect (h.ostep pr r) (h.wstep pr r) h.nz mp hp
  rcases seen p r with fail|⟨one,miss,either⟩
  · exact fail per
  obtain ⟨i,j,l,hit,diff⟩ :=
    retain_open one mp (mixed cyc pr.pos mp either) miss
  exact diff (eq i j l hit).symm

end Plan

end PR034V9
