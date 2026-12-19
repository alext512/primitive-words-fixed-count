import PR034V9.Digits

/-! First passage to the next unit of the desired polarity.
The prefix preceding the passage has exactly the required height. -/

namespace PR034V9
variable {i : Nat} {b : Bool} {v w : Tape}

def height (b : Bool) (w : Tape) := if b then amount w else -amount w

theorem height_cons (a : Digit) (b : Bool) (w : Tape) :
    height b (a::w) = (if a.2 = b then 1 else -1) + height b w := by
  rcases a with ⟨i,s⟩
  cases b <;> cases s <;> simp [height,unit] <;> omega

theorem pass (local' : Mono i w) (b : Bool) (k : Int)
    (low : 0 ≤ k) (high : k < height b w) :
    ∃ u v, w = u ++ (i,b)::v ∧ height b u = k := by
  induction w generalizing k with
  | nil => simp [height] at high; omega
  | cons a w ih =>
    obtain ⟨eq,h⟩ := (mono_cons ..).mp local'
    rw [height_cons] at high
    by_cases hit : a.2 = b ∧ k = 0
    · have e : a = (i,b) := Prod.ext eq hit.1
      exact ⟨[],w,by simp [e],by simp [height,hit.2]⟩
    let d : Int := if a.2 = b then 1 else -1
    have le : 0 ≤ k-d := by unfold d; split <;> grind
    obtain ⟨u,v,e,t⟩ := ih h (k-d) le (by unfold d; omega)
    exact ⟨a::u,v,by simp [e],by rw [height_cons,t]; unfold d; omega⟩

theorem first_unit (local' : Mono i w) (pos : 0 < height b w) :
    ∃ u v, w = u ++ (i,b)::v ∧ BalancedWord i u ∧ Mono i v ∧
      amount w = unit b + amount v := by
  obtain ⟨u,v,rfl,e⟩ := pass local' b 0 (Int.le_refl _) pos
  have bal : amount u = 0 := by unfold height at e; split at e <;> omega
  simp only [mono_append,mono_cons] at local'
  exact ⟨u,v,rfl,⟨local'.1,bal⟩,local'.2.2,by simp [bal]⟩

theorem first_return (h : BalancedWord i ((i,b)::w)) :
    ∃ u v, w = u ++ (i,!b)::v ∧ BalancedWord i u ∧ BalancedWord i v := by
  obtain ⟨a,e⟩ := h
  change unit b + amount w = 0 at e
  have pos : 0 < height (!b) w := by
    cases b <;> simp [height,unit] at e ⊢ <;> omega
  obtain ⟨u,v,k,x,y,z⟩ := first_unit ((mono_cons ..).mp a).2 pos
  rw [unit_not] at z
  exact ⟨u,v,k,x,y,by omega⟩

end PR034V9
