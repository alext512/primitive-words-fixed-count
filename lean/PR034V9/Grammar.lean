import PR034V9.Finite

/-! Explicit context-free grammar semantics. Every start symbol,
unary rule, binary rule and terminal alternative ranges over a finite
set. A leaf produces the empty word or one symbol. Root alternatives
are equivalent to an extra start symbol with unit productions. -/

namespace PR034V9

abbrev Lang (α : Type) := List α → Prop

structure SyntaxG (N α : Type) where
  leaf : N → Lang α
  unary : N → N → Prop
  binary : N → N → N → Prop

inductive Parse {N α : Type} (g : SyntaxG N α) : N → List α → Prop
  | leaf {i w} (h : g.leaf i w) : Parse g i w
  | unary {i j w} (h : g.unary i j) (sub : Parse g j w) : Parse g i w
  | binary {i j k v w} (h : g.binary i j k) (l : Parse g j v) (r : Parse g k w) :
      Parse g i (v++w)

def acceptsG {N α : Type} (g : SyntaxG N α) (root : N → Prop) : Lang α :=
  fun w => ∃ i, root i ∧ Parse g i w

structure Grammar (α : Type) where
  N : Type
  finite : Enumerated N
  g : SyntaxG N α
  root : N → Prop
  terminals : ∀ i, Enumerated {w // g.leaf i w}
  short : ∀ i w, g.leaf i w → w.length ≤ 1

def Grammar.language {α : Type} (G : Grammar α) := acceptsG G.g G.root
def CFL {α : Type} (L : Lang α) := ∃ G : Grammar α, ∀ w, G.language w ↔ L w

variable {α β : Type} {L K : Lang α}

theorem Grammar.cfl (G : Grammar α) : CFL G.language :=
  ⟨G,fun _ => Iff.rfl⟩

theorem CFL.congr (a : CFL L) (h : ∀ w, L w ↔ K w) : CFL K := by
  obtain ⟨G,g⟩ := a
  exact ⟨G,fun w => (g w).trans (h w)⟩

theorem CFL.of_few (words : List (List α)) (bound : ∀ w, L w → w ∈ words)
    (small : ∀ w, L w → w.length ≤ 1) : CFL L := by
  let G : Grammar α :=
    ⟨Unit,Enumerated.unit,⟨fun _ => L,fun _ _ => False,fun _ _ _ => False⟩,
      fun _ => True,fun _ => Enumerated.image words bound,fun _ => small⟩
  refine ⟨G,fun w => ⟨?_,fun h => ⟨(),trivial,.leaf h⟩⟩⟩
  rintro ⟨i,_,t⟩
  cases t with
  | leaf h => exact h
  | unary h _ => exact False.elim h
  | binary h _ _ => exact False.elim h

theorem CFL.empty (α : Type) : CFL (α := α) (fun _ => False) :=
  CFL.of_few [] (fun _ h => False.elim h) (fun _ h => False.elim h)

theorem CFL.eps (α : Type) : CFL (α := α) (fun w => w = []) :=
  CFL.of_few [[]] (by simp) (by simp)

theorem CFL.letter (a : α) : CFL (fun w => w = [a]) :=
  CFL.of_few [[a]] (by simp) (by simp)

end PR034V9
