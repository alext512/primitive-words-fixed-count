import PR034V9.Passage

/-! A grammar for a single balanced block. Both orders of opposite
units are permitted, and intermediate heights can have either sign. -/

namespace PR034V9

namespace Balance
abbrev NT := Option (Sum Bool Bool)
abbrev lit (b : Bool) : NT := some (.inl b)
abbrev rest (b : Bool) : NT := some (.inr b)

inductive Rule : NT → NT → NT → Prop
  | join : Rule none none none
  | openB (b : Bool) : Rule none (lit b) (rest b)
  | closeB (b : Bool) : Rule (rest b) none (lit (!b))

def g (i : Nat) : SyntaxG NT Digit where
  leaf
    | none => fun w => w = []
    | some (.inl b) => fun w => w = [(i,b)]
    | some (.inr _) => fun _ => False
  unary := fun _ _ => False
  binary := Rule

def meaning (i : Nat) : NT → Lang Digit
  | none => BalancedWord i
  | some (.inl b) => fun w => w = [(i,b)]
  | some (.inr b) => fun w => ∃ u, BalancedWord i u ∧ w = u ++ [(i,!b)]

variable {i : Nat} {s : NT} {w : Tape}

theorem sound (h : Parse (g i) s w) : meaning i s w := by
  induction h with
  | @leaf s w h =>
    rcases s with _|(_|_)
    · change w = [] at h
      subst w
      exact ⟨mono_nil i,rfl⟩
    · exact h
    · exact False.elim h
  | unary h _ => exact False.elim h
  | binary h _ _ l r =>
    cases h with
    | join => exact ⟨(mono_append ..).mpr ⟨l.1,r.1⟩,by rw [amount_append,l.2,r.2]; rfl⟩
    | openB b =>
      obtain ⟨u,bal,t⟩ := r
      change _ = [(i,b)] at l
      rw [l,t]
      change BalancedWord i _
      simp [BalancedWord,bal.1,bal.2]; omega
    | closeB b => exact ⟨_,l,by rw [show _ = [(i,!b)] from r]⟩

theorem complete {w : Tape} (h : BalancedWord i w) : Parse (g i) none w := by
  match w with
  | [] => exact .leaf rfl
  | (j,b)::v =>
    have e : j = i := ((mono_cons ..).mp h.1).1
    subst j
    obtain ⟨u,t,e,x,y⟩ := first_return h
    rw [e]
    have r : Parse (g i) (rest b) (u ++ [(i,!b)]) :=
      .binary (j := none) (k := lit (!b)) (Rule.closeB b) (complete x) (.leaf rfl)
    have z : Parse (g i) none ([(i,b)] ++ (u ++ [(i,!b)])) :=
      .binary (j := lit b) (k := rest b) (Rule.openB b) (.leaf rfl) r
    simpa using Parse.binary (g := g i) (i := none) Rule.join z (complete y)
termination_by w.length
decreasing_by all_goals rw [e]; simp <;> omega

end Balance

theorem balanced_cfl (i : Nat) : CFL (BalancedWord i) := by
  have sm : ∀ s, CFL ((Balance.g i).leaf s) := by
    rintro (_|(_|_))
    · exact CFL.eps _
    · exact CFL.letter _
    · exact CFL.empty _
  apply (macros (Enumerated.bool.sum Enumerated.bool).option (Balance.g i)
    (· = none) sm).congr
  intro w
  exact ⟨fun ⟨_,rfl,u⟩ => Balance.sound u, fun a => ⟨none,rfl,Balance.complete a⟩⟩

theorem BalancedWord.charge {i : Nat} {w : Tape} (h : BalancedWord i w) (j : Nat) :
    charge j w = 0 := by simp [h.1.charge,h.2]

end PR034V9
