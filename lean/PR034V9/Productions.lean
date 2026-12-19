import PR034V9.Substitute

/-! A conventional single-start grammar with a finite list of
productions. Expand the first nonterminal, emitting leading
terminals from left to right. -/

namespace PR034V9
abbrev Production (N α : Type) := N × List (Sum N α)

inductive Leftmost {N α : Type} (R : List (Production N α)) :
    List (Sum N α) → List α → Prop
  | done : Leftmost R [] []
  | emit {a s w} (p : Leftmost R s w) : Leftmost R (.inr a :: s) (a::w)
  | step {i rhs s w} (rule : (i,rhs) ∈ R) (p : Leftmost R (rhs++s) w) :
      Leftmost R (.inl i :: s) w

def HasGrammar {α : Type} (L : Lang α) : Prop :=
  ∃ (N : Type) (_ : Enumerated N) (S : N) (R : List (Production N α)),
    ∀ w, Leftmost R [.inl S] w ↔ L w

namespace Grammar
variable {α : Type} (G : Grammar α)

abbrev NT := Option G.N
abbrev Atom := Sum G.NT α
abbrev refN (i : G.N) : G.Atom := .inl (some i)

inductive Allowed : G.NT → List G.Atom → Prop
  | start {i} (h : G.root i) : Allowed none [G.refN i]
  | leaf {i w} (h : G.g.leaf i w) : Allowed (some i) (w.map Sum.inr)
  | unary {i j} (h : G.g.unary i j) : Allowed (some i) [G.refN j]
  | binary {i j k} (h : G.g.binary i j k) : Allowed (some i) [G.refN j,G.refN k]

def Presents (R : List (Production G.NT α)) :=
  ∀ i w, (i,w) ∈ R ↔ G.Allowed i w

theorem listed : ∃ R, G.Presents R := by
  classical
  obtain ⟨ns,h⟩ := G.finite
  obtain ⟨pairs,p⟩ := G.finite.prod G.finite
  obtain ⟨triples,t⟩ := G.finite.prod (G.finite.prod G.finite)
  obtain ⟨terms,u⟩ := G.finite.sigma G.terminals
  let starts : List (Production G.NT α) := ns.map (fun i => (none,[G.refN i]))
  let leaves : List (Production G.NT α) := terms.map
    (fun z => (some z.1,z.2.val.map Sum.inr))
  let units : List (Production G.NT α) := pairs.map
    (fun z => (some z.1,[G.refN z.2]))
  let forks : List (Production G.NT α) := triples.map
    (fun z => (some z.1,[G.refN z.2.1,G.refN z.2.2]))
  let all := starts ++ (leaves ++ (units ++ forks))
  refine ⟨all.filter (fun z => decide (G.Allowed z.1 z.2)),?_⟩
  intro i w
  rw [List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun a => ⟨?_,a⟩⟩
  simp only [all,List.mem_append]
  cases a with
  | @start j b => exact Or.inl (List.mem_map.mpr ⟨j,h j,rfl⟩)
  | @leaf j v b =>
    exact Or.inr (Or.inl (List.mem_map.mpr ⟨⟨j,⟨v,b⟩⟩,u _,rfl⟩))
  | @unary j k b =>
    exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨(j,k),p _,rfl⟩)))
  | @binary j k l b =>
    exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨(j,k,l),t _,rfl⟩)))

theorem short_rhs {R : List (Production G.NT α)} (a : G.Presents R)
    {i w} (m : (i,w) ∈ R) : w.length ≤ 2 := by
  cases (a i w).mp m with
  | leaf h => rw [List.length_map]; exact Nat.le_trans (G.short _ _ h) (by decide)
  | start | unary | binary => simp

end Grammar

end PR034V9
