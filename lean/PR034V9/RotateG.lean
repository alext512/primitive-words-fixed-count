import PR034V9.Substitute

/-! Cyclic shift of a context-free language, including the empty
word. Walk up the parse tree, outputting the right context before
the left context. Both endpoints of a leaf are legal cuts. -/

namespace PR034V9

def Cyclic {α : Type} (L : Lang α) : Lang α :=
  fun w => ∃ a b, L (a++b) ∧ w = b++a

namespace RotateG
variable {N α : Type}
abbrev Node (N : Type) := Option (Sum N N)
abbrev down (i : N) : Node N := some (.inl i)
abbrev up (i : N) : Node N := some (.inr i)

inductive One (g : SyntaxG N α) : Node N → Node N → Prop
  | lower {i j} (h : g.unary i j) : One g (down i) (down j)
  | rise {i j} (h : g.unary i j) : One g (up j) (up i)

inductive Two (g : SyntaxG N α) : Node N → Node N → Node N → Prop
  | lower {i j k} (h : g.binary i j k) : Two g (down i) (down j) (down k)
  | left {i j k} (h : g.binary i j k) : Two g (up j) (down k) (up i)
  | right {i j k} (h : g.binary i j k) : Two g (up k) (up i) (down j)
  | before (i : N) : Two g none (down i) (up i)
  | after (i : N) : Two g none (up i) (down i)

def leaf (G : Grammar α) : Node G.N → Lang α
  | none => fun _ => False
  | .some (.inl i) => G.g.leaf i
  | .some (.inr i) => fun w => G.root i ∧ w = []

def rules (G : Grammar α) : SyntaxG (Node G.N) α :=
  ⟨leaf G,One G.g,Two G.g⟩

def Context (G : Grammar α) (i : G.N) (w : List α) : Prop :=
  ∃ l r, w = r++l ∧ ∀ z, Parse G.g i z → G.language (l++z++r)

def meaning (G : Grammar α) : Node G.N → Lang α
  | none => Cyclic G.language
  | .some (.inl i) => Parse G.g i
  | .some (.inr i) => Context G i

variable {G : Grammar α} {i : G.N} {w : List α}

theorem sound {q : Node G.N} (h : Parse (rules G) q w) : meaning G q w := by
  induction h with
  | @leaf q w a =>
    rcases q with _|(i|i)
    · exact False.elim a
    · exact Parse.leaf a
    · obtain ⟨r,rfl⟩ := a
      exact ⟨[],[],rfl,fun _ p => ⟨i,r,by simpa using p⟩⟩
  | unary a _ ih =>
    cases a with
    | lower e => exact Parse.unary e ih
    | rise e =>
      obtain ⟨l,r,h,k⟩ := ih
      exact ⟨l,r,h,fun _ p => k _ (.unary e p)⟩
  | @binary i j k v w a _ _ x y =>
    cases a with
    | lower e => exact Parse.binary e x y
    | left e =>
      obtain ⟨l,r,rfl,f⟩ := y
      exact ⟨l,v++r,(List.append_assoc _ _ _).symm,fun z p =>
        by simpa [List.append_assoc] using f _ (.binary e p x)⟩
    | right e =>
      obtain ⟨l,r,rfl,f⟩ := x
      exact ⟨l++w,r,List.append_assoc _ _ _,fun z p =>
        by simpa [List.append_assoc] using f _ (.binary e y p)⟩
    | before i =>
      obtain ⟨l,r,rfl,f⟩ := y
      exact ⟨l,v++r,by simpa [List.append_assoc] using f _ x,
        (List.append_assoc _ _ _).symm⟩
    | after i =>
      obtain ⟨l,r,rfl,f⟩ := x
      exact ⟨l++w,r,f _ y,List.append_assoc _ _ _⟩

theorem down_parse (h : Parse G.g i w) : Parse (rules G) (down i) w := by
  induction h with
  | leaf a => exact .leaf a
  | unary e _ t => exact .unary (One.lower e) t
  | binary e _ _ a b => exact .binary (Two.lower e) a b

theorem cut (h : Parse G.g i w) (a b c : List α) (eq : w = a++b)
    (ctx : Parse (rules G) (up i) c) : Parse (rules G) none (b++c++a) := by
  induction h generalizing a b c with
  | @leaf i w t =>
    have len := G.short _ _ t
    rw [eq,List.length_append] at len
    cases a with
    | nil =>
      simp only [List.nil_append] at eq
      subst w
      simpa using (Parse.binary (g := rules G) (Two.before i) (down_parse (.leaf t)) ctx)
    | cons x a =>
      have e : b = [] := List.eq_nil_of_length_eq_zero (by simp at len; omega)
      subst b
      rw [List.append_nil] at eq
      subst w
      exact .binary (Two.after i) ctx (down_parse (.leaf t))
  | unary e _ ih => exact ih _ _ _ eq (.unary (One.rise e) ctx)
  | @binary i j k v w e _ _ left right =>
    rcases List.append_eq_append_iff.mp eq with ⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
    · have h := right t b (c++v) rfl (.binary (Two.right e) ctx (down_parse ‹Parse G.g j v›))
      simpa [List.append_assoc] using h
    · have h := left a t (w++c) rfl (.binary (Two.left e) (down_parse ‹Parse G.g k w›) ctx)
      simpa [List.append_assoc] using h

end RotateG

theorem CFL.cyclic {α : Type} {L : Lang α} (a : CFL L) : CFL (Cyclic L) := by
  obtain ⟨G,eq⟩ := a
  have small : ∀ i, CFL ((RotateG.rules G).leaf i) := by
    rintro (_|(i|i))
    · exact CFL.empty _
    · exact CFL.literals (G.terminals i)
    · exact (CFL.eps _).guard (G.root i)
  apply (macros (G.finite.sum G.finite).option (RotateG.rules G)
    (fun q => q = none) small).congr
  intro w
  constructor
  · rintro ⟨_,rfl,h⟩
    obtain ⟨u,v,t,e⟩ := RotateG.sound h
    exact ⟨u,v,(eq _).mp t,e⟩
  · rintro ⟨u,v,t,rfl⟩
    obtain ⟨i,s,p⟩ := (eq _).mpr t
    exact ⟨none,rfl,by simpa using RotateG.cut p u v [] rfl (.leaf ⟨s,rfl⟩)⟩

end PR034V9
