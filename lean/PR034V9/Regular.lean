import PR034V9.Stamp

/-! The regular filters needed for ordered signed runs. For a
concatenation, record the pair of endpoint summaries at every cut. -/

namespace PR034V9
variable {α : Type} {L K : Lang α}

namespace Stamp

def product (a b : Stamp α) : Stamp α where
  S := a.S × b.S
  finite := a.finite.prod b.finite
  val := fun w => (a.val w,b.val w)
  combine := fun x y => (a.combine x.1 y.1,b.combine x.2 y.2)
  law := fun u v => by simp only [a.law,b.law]

def cuts (a b : Stamp α) (w : List α) (i : a.S) (j : b.S) : Prop :=
  ∃ x y, w = x++y ∧ a.val x = i ∧ b.val y = j

theorem cuts_join (a b : Stamp α) (u v : List α) (i : a.S) (j : b.S) :
    cuts a b (u++v) i j ↔
      (∃ r, cuts a b u i r ∧ b.combine r (b.val v) = j) ∨
      (∃ r, cuts a b v r j ∧ a.combine (a.val u) r = i) := by
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    rcases List.append_eq_append_iff.mp h with ⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
    · exact .inr ⟨_,⟨t,y,rfl,rfl,rfl⟩,(a.law u t).symm⟩
    · exact .inl ⟨_,⟨x,t,rfl,rfl,rfl⟩,(b.law t v).symm⟩
  · rintro (⟨_,⟨x,y,rfl,rfl,rfl⟩,rfl⟩|⟨_,⟨x,y,rfl,rfl,rfl⟩,rfl⟩)
    · exact ⟨x,y++v,List.append_assoc _ _ _,rfl,b.law _ _⟩
    · exact ⟨u++x,y,(List.append_assoc _ _ _).symm,a.law _ _,rfl⟩

def sequence (a b : Stamp α) : Stamp α where
  S := a.S × b.S × (a.S → b.S → Prop)
  finite := a.finite.prod (b.finite.prod
    (a.finite.functions (b.finite.functions Enumerated.prop)))
  val := fun w => (a.val w,b.val w,cuts a b w)
  combine := fun x y => (a.combine x.1 y.1,b.combine x.2.1 y.2.1,fun i j =>
    (∃ r, x.2.2 i r ∧ b.combine r y.2.1 = j) ∨
    (∃ r, y.2.2 r j ∧ a.combine x.1 r = i))
  law := by
    intro u v
    dsimp only
    rw [a.law,b.law]
    exact Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun j =>
      propext (cuts_join a b u v i j)))

end Stamp

namespace Regular

theorem congr (a : Regular L) (h : ∀ w, L w ↔ K w) : Regular K := by
  obtain ⟨s,t,b⟩ := a
  exact ⟨s,t,fun w => (b w).trans (h w)⟩

theorem or (a : Regular L) (b : Regular K) : Regular (fun w => L w ∨ K w) := by
  obtain ⟨s,t,h⟩ := a
  obtain ⟨u,v,k⟩ := b
  exact ⟨s.product u,fun z => t z.1 ∨ v z.2,fun w => or_congr (h w) (k w)⟩

theorem join (a : Regular L) (b : Regular K) : Regular (joinL L K) := by
  obtain ⟨s,t,h⟩ := a
  obtain ⟨u,v,k⟩ := b
  refine ⟨s.sequence u,fun z => ∃ i j, z.2.2 i j ∧ t i ∧ v j,fun w => ?_⟩
  change (∃ i j, Stamp.cuts s u w i j ∧ t i ∧ v j) ↔ _
  constructor
  · rintro ⟨_,_,⟨x,y,rfl,rfl,rfl⟩,p,q⟩
    exact ⟨x,y,(h _).mp p,(k _).mp q,rfl⟩
  · rintro ⟨x,y,p,q,rfl⟩
    exact ⟨_,_,⟨x,y,rfl,rfl,rfl⟩,(h _).mpr p,(k _).mpr q⟩

theorem eps (α : Type) : Regular (α := α) (fun w => w = []) := by
  let s : Stamp α := ⟨Prop,Enumerated.prop,fun w => w = [],And,
    fun _ _ => propext List.append_eq_nil_iff⟩
  exact ⟨s,id,fun _ => Iff.rfl⟩

theorem letter (c : α) : Regular (fun w => w = [c]) := by
  let s : Stamp α :=
    ⟨Prop × Prop,Enumerated.prop.prod Enumerated.prop,fun w => (w = [],w = [c]),
      fun a b => (a.1 ∧ b.1,a.1 ∧ b.2 ∨ a.2 ∧ b.1),
      fun _ _ => Prod.ext (propext List.append_eq_nil_iff) (propext List.append_eq_singleton_iff)⟩
  exact ⟨s,Prod.snd,fun _ => Iff.rfl⟩

theorem only (P : α → Prop) : Regular (fun w => ∀ a ∈ w, P a) := by
  let s : Stamp α := ⟨Prop,Enumerated.prop,fun w => ∀ a ∈ w, P a,And,
    fun _ _ => by apply propext; simp [List.mem_append]; grind⟩
  exact ⟨s,id,fun _ => Iff.rfl⟩

theorem repeats (a : α) : Regular (fun w => ∃ n, w = List.replicate n a) := by
  apply (only (· = a)).congr
  intro w
  exact ⟨fun h => ⟨w.length,List.eq_replicate_iff.mpr ⟨rfl,h⟩⟩,
    fun ⟨_,e⟩ => (List.eq_replicate_iff.mp e).2⟩

end Regular

end PR034V9
