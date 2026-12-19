import PR034V9.Pull
import PR034V9.Spin
import PR034V9.Assemble

/-! Discharge all six language laws in finite grammar semantics. -/

namespace PR034V9
variable {n : Nat} {T : Labels}

theorem CFL.repeats {α : Type} (a : α) : CFL (fun w => ∃ k, w = List.replicate k a) := by
  apply (CFL.letter a).many.congr
  intro w
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0,rfl⟩
    | cons h _ ih =>
      obtain ⟨k,rfl⟩ := ih
      subst h
      exact ⟨k+1,(List.replicate_succ ..).symm⟩
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => exact .nil
    | succ k ih => rw [List.replicate_succ]; exact Many.cons (u := [a]) rfl ih

theorem single_pos : CF 1 (fun x => 0 < x 0) := by
  have t : CFL (slot 0 (0 < ·)) := by
    apply ((CFL.letter (0,true)).join (CFL.repeats (0,true))).congr
    intro w
    rw [slot_pos]
    constructor
    · rintro ⟨_,_,rfl,⟨k,rfl⟩,rfl⟩
      exact ⟨k,(List.replicate_succ ..).symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,_,rfl,⟨k,rfl⟩,List.replicate_succ ..⟩
  apply t.congr
  intro w
  constructor
  · rintro ⟨z,p,rfl⟩
    exact ⟨fun _ => z,fun _ => rfl,p,by simp [enc]⟩
  · rintro ⟨x,_,p,rfl⟩
    exact ⟨x 0,p,by simp [enc]⟩

theorem CF.positive (pos : 0 < n) : CF n (fun x => 0 < total n x) := by
  let g : Grouping n 1 :=
    ⟨fun i => i*n,by simp,by simp,by intro i _; dsimp only; rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right pos⟩
  apply CF.congr _ (single_pos.pull (by decide) g (fun _ => 1) (by simp))
  intro x _
  simp [Grouping.apply,wrap,g,total]

theorem grammar_laws : Laws CF where
  congr := CF.congr
  positive := CF.positive
  union := fun _ => CF.union
  restrict := CF.restrict
  rotate := fun _ h _ l => h.rotate l
  pull := fun _ => CF.pull

/-- The signed language over labelled unary units, directly in terms
of finite grammars. -/
theorem signed_slots (pr : Primes T) (pos : 0 < n) (div : ∀ p ∈ T, p ∣ n) :
    CFL (encoded n (Qualifies T n)) :=
  signed_of_laws grammar_laws pr pos div

end PR034V9
