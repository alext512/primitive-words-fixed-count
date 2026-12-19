import PR034V9.Basic

/-! A signed unit carries a slot label and a polarity. A canonical
slot contains repetitions of a single signed unit, with the label
preserving the position even if several other slots are empty. -/

namespace PR034V9
abbrev Digit := Nat × Bool
abbrev Tape := List Digit
def unit (b : Bool) : Int := if b then 1 else -1
def amount (w : Tape) : Int := (w.map (fun a => unit a.2)).sum
def Mono (i : Nat) (w : Tape) : Prop := ∀ a ∈ w, a.1 = i
def BalancedWord (i : Nat) (w : Tape) : Prop := Mono i w ∧ amount w = 0

def charge (j : Nat) (w : Tape) : Int :=
  (w.map (fun a => if a.1 = j then unit a.2 else 0)).sum

def copies (i : Nat) (z : Int) : Tape :=
  List.replicate z.natAbs (i,decide (0 ≤ z))

variable {i j : Nat} {b : Bool} {v w : Tape} {z : Int}

theorem sum_list_append (l r : List Int) : (l++r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Int.add_assoc]

@[simp] theorem unit_not (b : Bool) : unit (!b) = -unit b := by cases b <;> decide

@[simp] theorem amount_nil : amount [] = 0 := rfl
@[simp] theorem amount_cons (a : Digit) (w : Tape) :
    amount (a::w) = unit a.2 + amount w := by simp [amount]
@[simp] theorem amount_append (v w : Tape) :
    amount (v++w) = amount v + amount w := by simp [amount,sum_list_append]

@[simp] theorem charge_nil (j : Nat) : charge j [] = 0 := rfl
@[simp] theorem charge_cons (j : Nat) (a : Digit) (w : Tape) :
    charge j (a::w) = (if a.1 = j then unit a.2 else 0) + charge j w := by simp [charge]
@[simp] theorem charge_append (j : Nat) (v w : Tape) :
    charge j (v++w) = charge j v + charge j w := by simp [charge,sum_list_append]

@[simp] theorem mono_nil (i : Nat) : Mono i [] := by simp [Mono]
@[simp] theorem mono_cons (i : Nat) (a : Digit) (w : Tape) :
    Mono i (a::w) ↔ a.1 = i ∧ Mono i w := List.forall_mem_cons
@[simp] theorem mono_append (i : Nat) (v w : Tape) :
    Mono i (v++w) ↔ Mono i v ∧ Mono i w := by simp [Mono,List.mem_append]; grind

theorem Mono.charge (h : Mono i w) (j : Nat) :
    charge j w = if i = j then amount w else 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨eq,u⟩ := (mono_cons ..).mp h
    rw [charge_cons,amount_cons,ih u,eq]
    split <;> omega

theorem repeat_amount (n i : Nat) (b : Bool) :
    amount (List.replicate n (i,b)) = (n : Int)*unit b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,amount_cons,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem repeat_mono (n i : Nat) (b : Bool) : Mono i (List.replicate n (i,b)) := by
  intro a m
  rw [(List.eq_replicate_iff.mp (Eq.refl (List.replicate n (i,b)))).2 _ m]

@[simp] theorem copies_amount (i : Nat) (z : Int) : amount (copies i z) = z := by
  rw [copies,repeat_amount,unit]
  split <;> simp_all <;> omega

@[simp] theorem copies_mono (i : Nat) (z : Int) : Mono i (copies i z) :=
  repeat_mono _ _ _

@[simp] theorem copies_charge (j i : Nat) (z : Int) :
    charge j (copies i z) = if i = j then z else 0 := by
  rw [(copies_mono i z).charge,copies_amount]

theorem copies_nonempty (i : Nat) (ne : z ≠ 0) : copies i z ≠ [] := by
  intro eq
  have t := copies_amount i z
  rw [eq,amount_nil] at t
  exact ne t.symm

theorem bit_value (z : Int) : (z.natAbs : Int)*unit (decide (0 ≤ z)) = z :=
  (repeat_amount z.natAbs 0 (decide (0 ≤ z))).symm.trans (copies_amount _ _)

end PR034V9
