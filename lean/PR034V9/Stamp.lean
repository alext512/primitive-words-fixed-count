import PR034V9.Product

/-! A finite summary of a word that composes across concatenation.
A predicate on the summary can be checked during a grammar parse. -/

namespace PR034V9

theorem Enumerated.prop : Enumerated Prop := by
  refine ⟨[False,True],fun p => ?_⟩
  by_cases a : p <;> simp [a]

theorem Enumerated.functions {S T : Type} (e : Enumerated S) (d : Enumerated T) :
    Enumerated (S → T) := by
  obtain ⟨xs,a⟩ := e
  obtain ⟨ys,b⟩ := d
  apply Enumerated.of_code (words ys xs.length) (fun f => xs.map f)
  · intro f
    refine words_mem (by simp) ?_
    intro z h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact b _
  · intro f g h
    funext x
    obtain ⟨i,l,eq⟩ := List.mem_iff_getElem.mp (a x)
    have t := congrArg (fun u : List T => u[i]?) h
    simpa [List.getElem?_map,l,eq] using t

structure Stamp (α : Type) where
  S : Type
  finite : Enumerated S
  val : List α → S
  combine : S → S → S
  law : ∀ u v, val (u++v) = combine (val u) (val v)

def Regular {α : Type} (L : Lang α) :=
  ∃ (s : Stamp α) (test : s.S → Prop), ∀ w, test (s.val w) ↔ L w

variable {α : Type} {L K : Lang α}

def Stamp.edge (s : Stamp α) : Edges s.S α α :=
  fun i a j w => j = s.combine i (s.val [a]) ∧ w = [a]

theorem Stamp.trace (s : Stamp α) (u w : List α) (q : s.S) (y : List α) :
    Trace s.edge (s.val u) w q y ↔ q = s.val (u++w) ∧ y = w := by
  induction w generalizing u y with
  | nil => simp [Trace.nil_iff,eq_comm]
  | cons a w ih =>
    rw [Trace.cons_iff]
    constructor
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,t,rfl⟩
      rw [← s.law] at t
      obtain ⟨rfl,rfl⟩ := (ih _ _).mp t
      simp
    · rintro ⟨rfl,rfl⟩
      exact ⟨s.val (u++[a]),[a],w,⟨s.law _ _,rfl⟩,(ih _ _).mpr ⟨by simp,rfl⟩,rfl⟩

theorem CFL.filter (a : CFL L) (b : Regular K) : CFL (fun w => L w ∧ K w) := by
  obtain ⟨s,test,h⟩ := b
  apply (a.transduce s.finite s.edge (fun q => q = s.val []) test
    (fun p c q => (CFL.letter c).guard (q = s.combine p (s.val [c])))).congr
  intro w
  constructor
  · rintro ⟨_,x,q,rfl,l,t,r⟩
    obtain ⟨rfl,rfl⟩ := (s.trace [] _ _ _).mp r
    exact ⟨l,(h _).mp t⟩
  · rintro ⟨l,t⟩
    exact ⟨_,w,s.val w,rfl,l,(h w).mpr t,(s.trace [] _ _ _).mpr ⟨rfl,rfl⟩⟩

end PR034V9
