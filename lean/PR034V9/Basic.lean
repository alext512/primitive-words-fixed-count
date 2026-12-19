import PR034V9.Inline

/-! Basic language operations, derived from finite grammar rules. -/

namespace PR034V9
variable {α β : Type} {L K : Lang α}

def joinL (L K : Lang α) : Lang α :=
  fun w => ∃ u v, L u ∧ K v ∧ w = u++v

inductive Many (L : Lang α) : List α → Prop
  | nil : Many L []
  | cons {u v} (h : L u) (k : Many L v) : Many L (u++v)

theorem Many.one {w : List α} (h : L w) : Many L w := by
  simpa using Many.cons h Many.nil

theorem Many.append {u v : List α} (h : Many L u) (t : Many L v) : Many L (u++v) := by
  induction h with
  | nil => exact t
  | cons a _ ih => rw [List.append_assoc]; exact .cons a ih

theorem CFL.union {L : β → Lang α} (en : Enumerated β) (all : ∀ i, CFL (L i)) :
    CFL (fun w => ∃ i, L i w) := by
  let g : SyntaxG β α := ⟨L,fun _ _ => False,fun _ _ _ => False⟩
  apply (macros en g (fun _ => True) all).congr
  intro w
  constructor
  · rintro ⟨i,_,p⟩
    cases p with
    | leaf h => exact ⟨i,h⟩
    | unary h _ => exact False.elim h
    | binary h _ _ => exact False.elim h
  · rintro ⟨i,h⟩; exact ⟨i,trivial,.leaf h⟩

theorem CFL.or (a : CFL L) (b : CFL K) : CFL (fun w => L w ∨ K w) := by
  let f := fun t : Bool => if t then K else L
  have h : ∀ t, CFL (f t) := by rintro (_|_); exact a; exact b
  apply (CFL.union Enumerated.bool h).congr
  intro w
  exact ⟨fun ⟨t,u⟩ => by cases t; exact .inl u; exact .inr u,
    fun k => k.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩

theorem CFL.guard (a : CFL L) (P : Prop) : CFL (fun w => P ∧ L w) := by
  by_cases h : P
  · exact a.congr (by simp [h])
  · exact (CFL.empty α).congr (by simp [h])

theorem CFL.join (a : CFL L) (b : CFL K) : CFL (joinL L K) := by
  let g : SyntaxG (Option Bool) α :=
    ⟨fun i => match i with
       | none => fun _ => False
       | some false => L
       | some true => K,
     fun _ _ => False,
     fun i j k => i = none ∧ j = some false ∧ k = some true⟩
  have small : ∀ i, CFL (g.leaf i) := by
    rintro (_|(_|_))
    · exact CFL.empty _
    · exact a
    · exact b
  have read (i : Option Bool) (w : List α) (h : Parse g i w) :
      (match i with | none => joinL L K | some false => L | some true => K) w := by
    induction h with
    | @leaf i w h =>
      rcases i with _|(_|_)
      · exact False.elim h
      · exact h
      · exact h
    | unary h _ => exact False.elim h
    | binary h _ _ l r =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨_,_,l,r,rfl⟩
  apply (macros Enumerated.bool.option g (fun i => i = none) small).congr
  intro w
  constructor
  · rintro ⟨_,rfl,u⟩; exact read none _ u
  · rintro ⟨u,v,x,y,rfl⟩
    exact ⟨none,rfl,.binary (j := some false) (k := some true)
      ⟨rfl,rfl,rfl⟩ (.leaf x) (.leaf y)⟩

theorem CFL.many (a : CFL L) : CFL (Many L) := by
  let g : SyntaxG Bool α :=
    ⟨fun b => if b then L else (fun w => w = []),fun _ _ => False,
      fun i j k => i = false ∧ j = true ∧ k = false⟩
  have small : ∀ i, CFL (g.leaf i) := by
    rintro (_|_)
    · exact CFL.eps _
    · exact a
  have read (i : Bool) (w : List α) (h : Parse g i w) : (if i then L else Many L) w := by
    induction h with
    | @leaf i w h =>
      cases i with
      | false =>
        change w = [] at h
        subst w
        exact Many.nil
      | true => exact h
    | unary h _ => exact False.elim h
    | binary h _ _ l r =>
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact Many.cons l r
  apply (macros Enumerated.bool g (fun i => i = false) small).congr
  intro w
  constructor
  · rintro ⟨_,rfl,t⟩; exact read false _ t
  · intro h
    refine ⟨false,rfl,?_⟩
    induction h with
    | nil => exact .leaf rfl
    | cons h _ ih => exact .binary (j := true) (k := false) ⟨rfl,rfl,rfl⟩ (.leaf h) ih

theorem CFL.word (w : List α) : CFL (fun v => v = w) := by
  induction w with
  | nil => exact CFL.eps α
  | cons a w ih => exact ((CFL.letter a).join ih).congr (by simp [joinL])

end PR034V9
