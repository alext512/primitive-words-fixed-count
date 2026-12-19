import PR034V9.Code

/-! A complete finite certificate, with no pending recursive call.
Acceptance has only the emitted signs, the next weighted list and
the final scalar comparison available. -/

namespace PR034V9

inductive Certificate : Labels → Nat → Type where
  | finish (n : Nat) : Certificate [] n
  | step {T : Labels} {n : Nat} (e : Branch T n)
      (tail : Certificate e.labels e.count) : Certificate T n

namespace Certificate
variable {T : Labels} {n : Nat} {x : Seq}

def depth : {T : Labels} → {n : Nat} → Certificate T n → Nat
  | _, _, .finish _ => 0
  | _, _, .step _ c => c.depth + 1

def accepts : {T : Labels} → {n : Nat} → Certificate T n → Seq → Prop
  | _, _, .finish n, x => 0 < total n x
  | _, _, .step e c, x => e.test x ∧ c.accepts (e.emit x)

theorem depth_le (c : Certificate T n) : c.depth ≤ T.length := by
  induction c with
  | finish => exact Nat.le_refl _
  | step e _ ih => exact Nat.lt_of_le_of_lt ih e.reduces

theorem sound (c : Certificate T n) (cyc : Period n x) (yes : c.accepts x) :
    Qualifies T n x := by
  induction c generalizing x with
  | finish => exact ⟨yes,fun _ m => by cases m⟩
  | step e _ ih =>
    rw [accepts] at yes
    exact e.sound cyc yes.1 (ih (e.data cyc).cycle yes.2)

theorem complete (d : Data T n x) (ok : Qualifies T n x) :
    ∃ c : Certificate T n, c.accepts x := by
  generalize len : T.length = k
  induction k using Nat.strongRecOn generalizing T n x with
  | ind k ih =>
    subst k
    by_cases empty : T = []
    · subst T; exact ⟨.finish n,ok.1⟩
    obtain ⟨e,gate,next⟩ := Branch.cover d empty ok
    obtain ⟨c,yes⟩ := ih _ e.reduces (e.data d.cycle) next rfl
    exact ⟨.step e c,gate,yes⟩

theorem finite (T : Labels) (n : Nat) : Enumerated (Certificate T n) := by
  generalize len : T.length = k
  induction k using Nat.strongRecOn generalizing T n with
  | ind k ih =>
    subst k
    by_cases empty : T = []
    · subst T
      refine ⟨[.finish n],?_⟩
      intro c
      cases c with
      | finish => exact List.mem_cons_self
      | step e =>
        have bad := e.reduces
        simp at bad
    obtain ⟨es,all⟩ := Branch.finite T n
    have children (e : Branch T n) := ih _ e.reduces (T := e.labels) (n := e.count) rfl
    let tails := fun e => Classical.choose (children e)
    refine ⟨es.flatMap (fun e => (tails e).map (.step e)),?_⟩
    intro c
    cases c with
    | finish => exact False.elim (empty rfl)
    | step e t =>
      exact List.mem_flatMap.mpr ⟨e,all e,List.mem_map.mpr
        ⟨t,Classical.choose_spec (children e) t,rfl⟩⟩

end Certificate

theorem finite_test (T : Labels) (n : Nat) :
    ∃ menu : List (Certificate T n),
      (∀ c ∈ menu, c.depth ≤ T.length) ∧
      ∀ x : Seq, Data T n x →
        (Qualifies T n x ↔ ∃ c ∈ menu, c.accepts x) := by
  obtain ⟨menu,all⟩ := Certificate.finite T n
  refine ⟨menu,fun c _ => c.depth_le,fun x d => ⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨c,t⟩ := Certificate.complete d yes
    exact ⟨c,all c,t⟩
  · rintro ⟨c,_,test⟩
    exact c.sound d.cycle test

end PR034V9
