import PR034V9.Signals

/-! The finite-control choice of one entire passing record can be
made before any magnitudes are read. -/

namespace PR034V9

theorem finite_maps {α β γ : Type} (f : α → γ → β) (ds : List γ)
    (small : ∀ d ∈ ds, ∃ l : List β, ∀ x, f x d ∈ l) :
    ∃ L : List (List β), ∀ x, ds.map (f x) ∈ L := by
  induction ds with
  | nil => exact ⟨[[]],fun _ => List.mem_cons_self⟩
  | cons d ds ih =>
    obtain ⟨l,h⟩ := small _ List.mem_cons_self
    obtain ⟨L,u⟩ := ih (fun i a => small i (List.mem_cons_of_mem _ a))
    exact ⟨l.flatMap (fun x => L.map (List.cons x)),fun x => List.mem_flatMap.mpr
      ⟨_,h x,List.mem_map.mpr ⟨_,u x,rfl⟩⟩⟩

namespace Branch
variable {T : Labels} {n i d : Nat} {e : Branch T n} {x y : Seq}

def Record (e : Branch T n) :=
  {p : List (List Int) // ∃ v, Period n v ∧ e.test v ∧ e.record v = p}

theorem finite_records (e : Branch T n) : Enumerated e.Record := by
  have t (d : Nat) (m : d ∈ e.z.h::e.ds) : ∃ l, ∀ x, e.signal d x ∈ (l : List (List Int)) := by
    have a : Level e d := by
      rcases List.mem_cons.mp m with rfl|b
      · exact e.top
      · exact ⟨(e.shape.levels.1 _ b).1,(e.shape.levels.1 _ b).2⟩
    exact ⟨words [-1,0,1] (e.slots d),fun x => by rw [a.signal_eq]; exact profile_range _ _⟩
  obtain ⟨L,h⟩ := finite_maps (fun x d => e.signal d x) _ t
  apply Enumerated.of_code L (fun p : e.Record => p.val)
  · intro p
    obtain ⟨x,_,_,eq⟩ := p.property
    rw [← eq]
    exact h x
  · intro i j eq
    exact Subtype.ext eq

noncomputable def Record.witness (p : e.Record) : Seq :=
  Classical.choose p.property

theorem Record.ok (p : e.Record) :
    Period n p.witness ∧ e.test p.witness ∧ e.record p.witness = p.val :=
  Classical.choose_spec p.property

theorem via_record (e : Branch T n) (cyc : Period n x) :
    e.test x ↔ ∃ p : e.Record, e.Same (e.z.h::e.ds) x p.witness := by
  constructor
  · intro yes
    let p : e.Record := ⟨e.record x,x,cyc,yes,rfl⟩
    exact ⟨p,(e.same_record _ _).mp p.ok.2.2.symm⟩
  · rintro ⟨p,h⟩
    exact e.transfer_tests p.ok.1 cyc (fun _ m => (h _ m).symm) p.ok.2.1

end Branch

end PR034V9
