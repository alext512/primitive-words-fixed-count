import PR034V9.Trace

/-! The product grammar records the endpoints of the input
subpath at every nonterminal. -/

namespace PR034V9
namespace Product
variable {Q N α β : Type}

inductive One (Q : Type) (g : SyntaxG N α) : (Q × N × Q) → (Q × N × Q) → Prop
  | apply {p i q j} (h : g.unary i j) : One Q g (p,i,q) (p,j,q)

inductive Two (Q : Type) (g : SyntaxG N α) :
    (Q × N × Q) → (Q × N × Q) → (Q × N × Q) → Prop
  | apply {p i q j r k} (h : g.binary i j k) : Two Q g (p,i,r) (p,j,q) (q,k,r)

def combine (g : SyntaxG N α) (R : Edges Q α β) : SyntaxG (Q × N × Q) β :=
  ⟨fun (p,i,r) w => ∃ v, g.leaf i v ∧ Trace R p v r w,One Q g,Two Q g⟩

variable {g : SyntaxG N α} {R : Edges Q α β} {p q : Q} {i : N}
  {v : List α} {w : List β}

theorem lift (parse : Parse g i v) (path : Trace R p v q w) :
    Parse (combine g R) (p,i,q) w := by
  induction parse generalizing p q w with
  | leaf a => exact .leaf ⟨_,a,path⟩
  | unary a _ ih => exact .unary (One.apply a) (ih path)
  | binary a _ _ l r =>
    obtain ⟨_,_,_,x,y,rfl⟩ := path.split
    exact .binary (Two.apply a) (l x) (r y)

theorem lower {k : Q × N × Q} (parse : Parse (combine g R) k w) :
    ∃ v, Parse g k.2.1 v ∧ Trace R k.1 v k.2.2 w := by
  induction parse with
  | leaf h =>
    obtain ⟨v,t,a⟩ := h
    exact ⟨v,.leaf t,a⟩
  | unary e _ ih =>
    cases e with
    | apply a =>
      obtain ⟨_,x,t⟩ := ih
      exact ⟨_,.unary a x,t⟩
  | binary e _ _ l r =>
    cases e with
    | apply a =>
      obtain ⟨_,x,t⟩ := l
      obtain ⟨_,y,u⟩ := r
      exact ⟨_,.binary a x y,t.append u⟩

end Product

theorem CFL.transduce {Q α β : Type} {L : Lang α} (a : CFL L)
    (finite : Enumerated Q) (R : Edges Q α β) (start stop : Q → Prop)
    (edges : ∀ i c j, CFL (R i c j)) : CFL (transduction R start stop L) := by
  obtain ⟨G,eq⟩ := a
  let root : Q × G.N × Q → Prop := fun (p,i,q) => start p ∧ G.root i ∧ stop q
  have small : ∀ k, CFL ((Product.combine G.g R).leaf k) := by
    rintro ⟨p,i,q⟩
    have e := CFL.union (G.terminals i)
      (fun v => Trace.cfl finite edges p v.val q)
    exact e.congr (fun _ => ⟨fun ⟨v,k⟩ => ⟨_,v.property,k⟩,fun ⟨v,h,k⟩ => ⟨⟨v,h⟩,k⟩⟩)
  apply (macros (finite.prod (G.finite.prod finite)) (Product.combine G.g R) root small).congr
  intro w
  constructor
  · rintro ⟨⟨p,i,q⟩,⟨l,r,h⟩,parse⟩
    obtain ⟨v,x,t⟩ := Product.lower parse
    exact ⟨p,v,q,l,(eq v).mp ⟨i,r,x⟩,h,t⟩
  · rintro ⟨p,v,q,l,h,r,t⟩
    obtain ⟨i,k,x⟩ := (eq v).mpr h
    exact ⟨⟨p,i,q⟩,⟨l,k,r⟩,Product.lift x t⟩

end PR034V9
