import PR034V9.Product

/-! Substitution, homomorphic images and finite unions of literal
alternatives, including empty images. -/

namespace PR034V9
variable {α β : Type} {L : Lang α} {M : Lang β} {H : α → Lang β}

def Subst (H : α → Lang β) (v : List α) (w : List β) :=
  Trace (fun (_ : Unit) a (_ : Unit) => H a) () v () w

theorem Subst.cons {a : α} {v : List α} {u w : List β} (h : H a u) (k : Subst H v w) :
    Subst H (a::v) (u++w) := Trace.cons h k

theorem Subst.head {a : α} {v : List α} {w : List β} (h : Subst H (a::v) w) :
    ∃ u z, H a u ∧ Subst H v z ∧ w = u++z := by
  obtain ⟨_,u,z,x,y,e⟩ := Trace.cons_iff.mp h
  exact ⟨u,z,x,y,e⟩

theorem Subst.append {v v' : List α} {w w' : List β} (a : Subst H v w) (b : Subst H v' w') :
    Subst H (v++v') (w++w') := Trace.append a b

theorem Subst.empty (H : α → Lang β) : Subst H [] [] := Trace.nil _

theorem CFL.subst (a : CFL L) (h : ∀ i, CFL (H i)) :
    CFL (fun w => ∃ v, L v ∧ Subst H v w) := by
  have t := a.transduce Enumerated.unit (fun _ i _ => H i) (fun _ => True) (fun _ => True)
    (fun _ i _ => h i)
  exact t.congr (fun _ => ⟨fun ⟨_,v,_,_,l,_,s⟩ => ⟨v,l,s⟩,
    fun ⟨v,l,s⟩ => ⟨(),v,(),trivial,l,trivial,s⟩⟩)

theorem exact_subst (f : α → List β) (v : List α) (w : List β) :
    Subst (fun a z => z = f a) v w ↔ w = v.flatMap f := by
  induction v generalizing w with
  | nil =>
    constructor
    · intro h; exact (Trace.nil_iff.mp h).2
    · rintro rfl; exact Subst.empty _
  | cons a v ih =>
    rw [List.flatMap_cons]
    constructor
    · intro h
      obtain ⟨u,z,rfl,t,rfl⟩ := h.head
      rw [(ih _).mp t]
    · rintro rfl
      exact Subst.cons rfl ((ih _).mpr rfl)

theorem CFL.hom (a : CFL L) (f : α → List β) :
    CFL (fun w => ∃ v, L v ∧ w = v.flatMap f) := by
  exact (a.subst (fun i => CFL.word (f i))).congr
    (fun w => exists_congr (fun v => and_congr_right (fun _ => exact_subst f v w)))

theorem CFL.map (a : CFL L) (f : α → β) :
    CFL (fun w => ∃ v, L v ∧ w = v.map f) := by
  apply (a.hom (fun x => [f x])).congr
  intro w
  have eq (v : List α) : v.flatMap (fun x => [f x]) = v.map f := by
    induction v with
    | nil => rfl
    | cons h t ih => simp [ih]
  simp only [eq]

theorem CFL.literals (finite : Enumerated {v // L v}) : CFL L := by
  apply (CFL.union finite (fun i => CFL.word i.val)).congr
  intro w
  exact ⟨fun ⟨v,e⟩ => e.symm ▸ v.property,fun h => ⟨⟨w,h⟩,rfl⟩⟩

end PR034V9
