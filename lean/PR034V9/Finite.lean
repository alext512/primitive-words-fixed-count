import PR034V9.Enumeration

/-! Finite nonterminal sets may be indexed by products or by
finite disjoint unions of other finite sets. -/

namespace PR034V9
namespace Enumerated

theorem unit : Enumerated Unit := ⟨[()],by intro i; cases i; exact List.mem_cons_self⟩
theorem bool : Enumerated Bool := ⟨[false,true],by intro i; cases i <;> simp⟩
theorem fin (n : Nat) : Enumerated (Fin n) :=
  Enumerated.of_code (List.range n) Fin.val (fun x => List.mem_range.mpr x.isLt)
    (fun _ _ h => Fin.ext h)

variable {α β : Type}

theorem image {R : α → Prop} (xs : List α) (h : ∀ x, R x → x ∈ xs) :
    Enumerated {a // R a} :=
  Enumerated.of_code xs Subtype.val (fun a => h _ a.property)
    (fun _ _ eq => Subtype.ext eq)

theorem sub (a : Enumerated α) (R : α → Prop) : Enumerated {x // R x} := by
  obtain ⟨xs,h⟩ := a
  exact image xs (fun x _ => h x)

theorem prod (a : Enumerated α) (b : Enumerated β) : Enumerated (α × β) := by
  obtain ⟨xs,h⟩ := a
  obtain ⟨ys,k⟩ := b
  exact ⟨xs.flatMap (fun x => ys.map (Prod.mk x)),fun z =>
    List.mem_flatMap.mpr ⟨z.1,h _,List.mem_map.mpr ⟨z.2,k _,rfl⟩⟩⟩

theorem sum (a : Enumerated α) (b : Enumerated β) : Enumerated (Sum α β) := by
  obtain ⟨xs,h⟩ := a
  obtain ⟨ys,k⟩ := b
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr,?_⟩
  rintro (x|y)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,h _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨y,k _,rfl⟩)

theorem sigma {B : α → Type} (a : Enumerated α) (b : ∀ i, Enumerated (B i)) :
    Enumerated (Sigma B) := by
  obtain ⟨xs,h⟩ := a
  let ys := fun i => Classical.choose (b i)
  exact ⟨xs.flatMap (fun i => (ys i).map (Sigma.mk i)),fun z =>
    List.mem_flatMap.mpr ⟨z.1,h _,List.mem_map.mpr
      ⟨z.2,Classical.choose_spec (b z.1) z.2,rfl⟩⟩⟩

theorem option (a : Enumerated α) : Enumerated (Option α) := by
  obtain ⟨xs,h⟩ := a
  refine ⟨none :: xs.map some,?_⟩
  rintro (_|x)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,h _,rfl⟩)

end Enumerated

end PR034V9
