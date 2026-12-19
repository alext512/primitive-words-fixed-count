import PR034V9.Substitute

/-! Inverse homomorphism on a prescribed finite input alphabet.
A state is an unread suffix of one letter image. Pick the next
preimage letter exactly when the suffix is empty. -/

namespace PR034V9
namespace Decoder
variable {α β : Type}

def Rest (A : List α) (f : α → List β) :=
  {v : List β // v = [] ∨ ∃ a ∈ A, ∃ t, f a = t++v}

def idle (A : List α) (f : α → List β) : Rest A f := ⟨[],.inl rfl⟩

theorem finite (A : List α) (f : α → List β) : Enumerated (Rest A f) := by
  let suffixes := fun v : List β => (List.range (v.length+1)).map (fun n => v.drop n)
  apply Enumerated.image ([] :: A.flatMap (fun a => suffixes (f a)))
  intro v m
  rcases m with rfl|⟨a,l,t,e⟩
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,l,?_⟩)
    rw [e]
    exact List.mem_map.mpr ⟨t.length,List.mem_range.mpr (by simp; omega),by simp⟩

variable {A : List α} {f : α → List β}

def edge (s : Rest A f) (b : β) (r : Rest A f) (w : List α) : Prop :=
  (s.val = b::r.val ∧ w = []) ∨
  (s.val = [] ∧ ∃ a ∈ A, f a = b::r.val ∧ w = [a])

theorem local_cfl (s : Rest A f) (b : β) (r : Rest A f) : CFL (edge s b r) := by
  apply CFL.of_few ([] :: A.map (fun a => [a]))
  · rintro w (⟨_,rfl⟩|⟨_,a,m,_,rfl⟩)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,m,rfl⟩)
  · rintro w (⟨_,rfl⟩|⟨_,a,_,_,rfl⟩) <;> simp

theorem drain (s : Rest A f) : Trace edge s s.val (idle A f) [] := by
  generalize e : s.val = w
  induction w generalizing s with
  | nil => exact Trace.nil_iff.mpr ⟨Subtype.ext e,rfl⟩
  | cons b v ih =>
    have m := s.property
    rw [e] at m
    rcases m with h|⟨a,l,t,d⟩
    · cases h
    · let r : Rest A f := ⟨v,.inr ⟨a,l,t++[b],by simp [d]⟩⟩
      exact Trace.cons (u := []) (v := []) (.inl ⟨e,rfl⟩) (ih r rfl)

theorem run (nz : ∀ a ∈ A, f a ≠ []) (w : List α) (h : ∀ a ∈ w, a ∈ A) :
    Trace edge (idle A f) (w.flatMap f) (idle A f) w := by
  induction w with
  | nil => exact .nil _
  | cons a w ih =>
    have l := h _ List.mem_cons_self
    have ne := nz _ l
    cases t : f a with
    | nil => exact False.elim (ne t)
    | cons b v =>
      let r : Rest A f := ⟨v,.inr ⟨a,l,[b],t⟩⟩
      have head : Trace edge (idle A f) (b::v) (idle A f) [a] :=
        Trace.cons (u := [a]) (v := []) (.inr ⟨rfl,a,l,t,rfl⟩) (drain r)
      rw [List.flatMap_cons,t]
      exact head.append (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem sound {s : Rest A f} {v : List β} {w : List α}
    (path : Trace edge s v (idle A f) w) :
    (∀ a ∈ w, a ∈ A) ∧ v = s.val ++ w.flatMap f := by
  induction v generalizing s w with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Trace.nil_iff.mp path
    exact ⟨by simp,rfl⟩
  | cons b v ih =>
    obtain ⟨r,u,t,k,a,rfl⟩ := Trace.cons_iff.mp path
    obtain ⟨inside,eq⟩ := ih a
    rcases k with ⟨old,rfl⟩|⟨start,j,m,word,rfl⟩
    · exact ⟨inside,by simp [old,eq]⟩
    · exact ⟨List.forall_mem_cons.mpr ⟨m,inside⟩,by simp [start,eq,word]⟩

end Decoder

theorem CFL.inverse {α β : Type} {L : Lang β} (h : CFL L)
    (A : List α) (f : α → List β) (nz : ∀ a ∈ A, f a ≠ []) :
    CFL (fun w => (∀ a ∈ w, a ∈ A) ∧ L (w.flatMap f)) := by
  let endpoint := fun s => s = Decoder.idle A f
  apply (h.transduce (Decoder.finite A f) Decoder.edge endpoint endpoint Decoder.local_cfl).congr
  intro w
  constructor
  · rintro ⟨s,v,t,a,l,b,path⟩
    change s = Decoder.idle A f at a
    change t = Decoder.idle A f at b
    subst s t
    obtain ⟨ok,e⟩ := Decoder.sound path
    exact ⟨ok,by rw [e] at l; exact l⟩
  · rintro ⟨ok,l⟩
    exact ⟨_,_,_,rfl,l,rfl,Decoder.run nz w ok⟩

end PR034V9
