import PR034V9.Segment
import PR034V9.Regular

/-! Single-slot format and sign filters. A zero value contributes no
unit. The label of a unit fixes its slot, even across a zero. -/

namespace PR034V9
variable {i : Nat} {b : Bool} {w : Tape} {P Q : Int → Prop}

theorem copies_mul (i n : Nat) (b : Bool) :
    copies i ((n : Int) * unit b) = List.replicate n (i,b) := by
  cases n with
  | zero => simp [copies]
  | succ n => cases b <;> simp [copies,unit] <;> omega

theorem copies_nat (i n : Nat) : copies i (n : Int) = List.replicate n (i,true) :=
  by simpa [unit] using copies_mul i n true

theorem copies_neg (i n : Nat) : copies i (-(n : Int)) = List.replicate n (i,false) :=
  by simpa [unit] using copies_mul i n false

def slot (i : Nat) (P : Int → Prop) : Lang Digit := fun w => ∃ z, P z ∧ w = copies i z

theorem slot_pos (i : Nat) (w : Tape) :
    slot i (0 < ·) w ↔ ∃ n, w = List.replicate (n+1) (i,true) := by
  constructor
  · rintro ⟨z,p,rfl⟩
    exact ⟨z.toNat-1,by rw [← copies_nat]; congr 1; omega⟩
  · rintro ⟨n,rfl⟩
    exact ⟨↑(n+1 : Nat),by omega,(copies_nat i _).symm⟩

theorem slot_neg (i : Nat) (w : Tape) :
    slot i (· < 0) w ↔ ∃ n, w = List.replicate (n+1) (i,false) := by
  constructor
  · rintro ⟨z,p,rfl⟩
    exact ⟨(-z).toNat-1,by rw [← copies_neg]; congr 1; omega⟩
  · rintro ⟨n,rfl⟩
    exact ⟨-↑(n+1 : Nat),by omega,(copies_neg i _).symm⟩

theorem Regular.slot_congr (r : Regular (slot i P)) (e : ∀ z, P z ↔ Q z) :
    Regular (slot i Q) := r.congr (by simp only [slot,e,implies_true])

theorem Regular.slot_or (p : Regular (slot i P)) (q : Regular (slot i Q)) :
    Regular (slot i (fun z => P z ∨ Q z)) := by
  apply (p.or q).congr
  intro w
  simp only [slot,or_and_right,exists_or]

theorem Regular.singleton (i : Nat) (z : Int) : Regular (slot i (· = z)) := by
  have r (n : Nat) (a : Digit) : Regular (fun w => w = List.replicate n a) := by
    induction n with
    | zero => exact Regular.eps _
    | succ n ih =>
      apply ((Regular.letter a).join ih).congr
      simp [joinL,List.replicate_succ]
  exact (r z.natAbs (i,decide (0 ≤ z))).congr (by simp [slot,copies])

theorem Regular.nonempty_rep {α : Type} (a : α) :
    Regular (fun w => ∃ n, w = List.replicate (n+1) a) := by
  apply ((Regular.letter a).join (Regular.repeats a)).congr
  intro w
  constructor
  · rintro ⟨_,_,rfl,⟨n,rfl⟩,rfl⟩; exact ⟨n,(List.replicate_succ ..).symm⟩
  · rintro ⟨n,rfl⟩; exact ⟨[a],_,rfl,⟨n,rfl⟩,List.replicate_succ ..⟩

theorem Regular.positive (i : Nat) : Regular (slot i (0 < ·)) :=
  (Regular.nonempty_rep (i,true)).congr (fun w => (slot_pos i w).symm)

theorem Regular.negative (i : Nat) : Regular (slot i (· < 0)) :=
  (Regular.nonempty_rep (i,false)).congr (fun w => (slot_neg i w).symm)

theorem Regular.nonneg (i : Nat) : Regular (slot i (0 ≤ ·)) :=
  ((Regular.positive i).slot_or (Regular.singleton i 0)).slot_congr (by intro; omega)

theorem Regular.any (i : Nat) : Regular (slot i (fun _ => True)) :=
  ((Regular.negative i).slot_or (Regular.nonneg i)).slot_congr (by intro z; exact iff_true_intro (Int.lt_or_le z 0))

theorem Regular.sign (i : Nat) (z : Int) : Regular (slot i (fun a => a.sign = z.sign)) := by
  by_cases h : 0 < z
  · rw [Int.sign_eq_one_iff_pos.mpr h]
    exact (Regular.positive i).slot_congr (fun _ => Int.sign_eq_one_iff_pos.symm)
  by_cases k : z < 0
  · rw [Int.sign_eq_neg_one_iff_neg.mpr k]
    exact (Regular.negative i).slot_congr (fun _ => Int.sign_eq_neg_one_iff_neg.symm)
  rw [Int.sign_eq_zero_iff_zero.mpr (show z = 0 by omega)]
  exact (Regular.singleton i 0).slot_congr (fun _ => Int.sign_eq_zero_iff_zero.symm)

end PR034V9
