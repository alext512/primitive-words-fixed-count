import PR034V9.Basic

/-! A path indexed by its input and its concatenated outputs.
Each edge reads one input letter and can contribute a word from
a specified context-free language, possibly the empty word. -/

namespace PR034V9
abbrev Edges (Q α β : Type) := Q → α → Q → Lang β

inductive Trace {Q α β : Type} (R : Edges Q α β) : Q → List α → Q → List β → Prop
  | nil (q : Q) : Trace R q [] q []
  | cons {p a q u xs r v} (h : R p a q u) (t : Trace R q xs r v) :
      Trace R p (a::xs) r (u++v)

def transduction {Q α β : Type} (R : Edges Q α β) (start stop : Q → Prop) (L : Lang α) :
    Lang β := fun w => ∃ p v q, start p ∧ L v ∧ stop q ∧ Trace R p v q w

namespace Trace
variable {Q α β : Type} {R : Edges Q α β} {p q r : Q}
  {a : α} {xs ys : List α} {u v w : List β}

theorem nil_iff : Trace R p [] q w ↔ p = q ∧ w = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .nil _

theorem cons_iff :
    Trace R p (a::xs) r w ↔ ∃ q u v, R p a q u ∧ Trace R q xs r v ∧ w = u++v := by
  constructor
  · intro h; cases h with | cons a t => exact ⟨_,_,_,a,t,rfl⟩
  · rintro ⟨_,_,_,h,t,rfl⟩; exact .cons h t

theorem one_iff : Trace R p [a] q w ↔ R p a q w := by
  rw [cons_iff]
  constructor
  · rintro ⟨_,_,_,h,t,rfl⟩
    obtain ⟨rfl,rfl⟩ := nil_iff.mp t
    simpa using h
  · intro h; exact ⟨q,w,[],h,.nil _,by simp⟩

theorem append (a : Trace R p xs q u) (b : Trace R q ys r v) :
    Trace R p (xs++ys) r (u++v) := by
  induction a with
  | nil => exact b
  | cons e _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons e (ih b)

theorem split (t : Trace R p (xs++ys) r w) :
    ∃ q u v, Trace R p xs q u ∧ Trace R q ys r v ∧ w = u++v := by
  induction xs generalizing p w with
  | nil => exact ⟨p,[],w,.nil _,t,rfl⟩
  | cons a xs ih =>
    rw [List.cons_append] at t
    obtain ⟨q,u,v,e,b,rfl⟩ := cons_iff.mp t
    obtain ⟨z,x,y,h,k,rfl⟩ := ih b
    exact ⟨z,u++x,y,.cons e h,k,by rw [List.append_assoc]⟩

theorem cfl (finite : Enumerated Q) (edges : ∀ i c j, CFL (R i c j))
    (p : Q) (xs : List α) (q : Q) : CFL (Trace R p xs q) := by
  induction xs generalizing p with
  | nil => exact ((CFL.eps β).guard (p = q)).congr (fun _ => nil_iff.symm)
  | cons a xs ih =>
    let f := fun r => joinL (R p a r) (Trace R r xs q)
    have h : ∀ r, CFL (f r) := fun r => (edges _ _ _).join (ih _)
    exact (CFL.union finite h).congr (fun _ => cons_iff.symm)

end Trace

end PR034V9
