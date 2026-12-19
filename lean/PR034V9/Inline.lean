import PR034V9.Grammar

/-! Replace any finite collection of context-free leaf languages by
ordinary productions. The disjoint copy below a leaf never returns to
the upper grammar. -/

namespace PR034V9
namespace Inline
variable {N α : Type}

abbrev Node (G : N → Grammar α) := Sum N ((i : N) × (G i).N)

inductive One (g : SyntaxG N α) (G : N → Grammar α) : Node G → Node G → Prop
  | outer {i j} (h : g.unary i j) : One g G (.inl i) (.inl j)
  | enter {i a} (h : (G i).root a) : One g G (.inl i) (.inr ⟨i,a⟩)
  | inner {i a b} (h : (G i).g.unary a b) : One g G (.inr ⟨i,a⟩) (.inr ⟨i,b⟩)

inductive Two (g : SyntaxG N α) (G : N → Grammar α) : Node G → Node G → Node G → Prop
  | outer {i j k} (h : g.binary i j k) : Two g G (.inl i) (.inl j) (.inl k)
  | inner {i a b c} (h : (G i).g.binary a b c) :
      Two g G (.inr ⟨i,a⟩) (.inr ⟨i,b⟩) (.inr ⟨i,c⟩)

def atoms (G : N → Grammar α) : Node G → Lang α
  | .inl _ => fun _ => False
  | .inr ⟨i,a⟩ => (G i).g.leaf a

def flat (g : SyntaxG N α) (G : N → Grammar α) : SyntaxG (Node G) α :=
  ⟨atoms G,One g G,Two g G⟩

def root (G : N → Grammar α) (r : N → Prop) : Node G → Prop
  | .inl i => r i
  | .inr _ => False

def grammar (g : SyntaxG N α) (G : N → Grammar α) (en : Enumerated N) (r : N → Prop) :
    Grammar α where
  N := Node G
  finite := en.sum (en.sigma (fun i => (G i).finite))
  g := flat g G
  root := root G r
  terminals := by
    rintro (i|⟨i,a⟩)
    · exact Enumerated.image [] (fun _ h => False.elim h)
    · exact (G i).terminals a
  short := by
    rintro (i|⟨i,a⟩)
    · exact fun _ h => False.elim h
    · exact (G i).short a

variable {g : SyntaxG N α} {G : N → Grammar α} {i : N} {w : List α}

theorem inner (g : SyntaxG N α) {a : (G i).N} (h : Parse (G i).g a w) :
    Parse (flat g G) (.inr ⟨i,a⟩) w := by
  induction h with
  | leaf h => exact .leaf h
  | unary h _ ih => exact .unary (One.inner h) ih
  | binary h _ _ l r => exact .binary (Two.inner h) l r

theorem outer (eq : ∀ i w, (G i).language w ↔ g.leaf i w) (h : Parse g i w) :
    Parse (flat g G) (.inl i) w := by
  induction h with
  | leaf h =>
    obtain ⟨_,r,a⟩ := (eq _ _).mpr h
    exact .unary (One.enter r) (inner g a)
  | unary h _ ih => exact .unary (One.outer h) ih
  | binary h _ _ l r => exact .binary (Two.outer h) l r

def meaning (g : SyntaxG N α) (G : N → Grammar α) : Node G → Lang α
  | .inl i => Parse g i
  | .inr ⟨i,a⟩ => Parse (G i).g a

theorem lower (eq : ∀ i w, (G i).language w ↔ g.leaf i w)
    {k : Node G} (h : Parse (flat g G) k w) : meaning g G k w := by
  induction h with
  | @leaf k w h =>
    rcases k with i|⟨i,a⟩
    · exact False.elim h
    · exact Parse.leaf h
  | unary h _ a =>
    cases h with
    | outer t => exact Parse.unary t a
    | enter t => exact Parse.leaf ((eq _ _).mp ⟨_,t,a⟩)
    | inner t => exact Parse.unary t a
  | binary h _ _ a b =>
    cases h with
    | outer t => exact Parse.binary t a b
    | inner t => exact Parse.binary t a b

end Inline

theorem macros {N α : Type} (en : Enumerated N) (g : SyntaxG N α) (r : N → Prop)
    (small : ∀ i, CFL (g.leaf i)) : CFL (acceptsG g r) := by
  let G := fun i => Classical.choose (small i)
  have eq (i : N) (w : List α) : (G i).language w ↔ g.leaf i w :=
    Classical.choose_spec (small i) w
  refine ⟨Inline.grammar g G en r,fun w => ⟨?_,?_⟩⟩
  · rintro ⟨i,h,p⟩
    change Inline.Node G at i
    rcases i with i|i
    · exact ⟨i,h,Inline.lower eq p⟩
    · exact False.elim h
  · rintro ⟨i,h,p⟩
    exact ⟨Sum.inl i,h,Inline.outer eq p⟩

end PR034V9
