import PR034V9.Data
import PR034V9.Prepare

/-! The boundary cover and its irredundant subfamilies. The
condition on a private label expressly refers to the current family. -/

namespace PR034V9

def Sees (ps : Labels) (x : Seq) (h t p : Nat) :=
  ¬ Period (step ps p) (block x h t)

def Covers (ps : Labels) (x : Seq) (h : Nat) (C : List Nat) :=
  ∀ p ∈ ps, ∃ t ∈ C, Sees ps x h t p

structure Private (ps : Labels) (x : Seq) (h : Nat) (C : List Nat) (s q : Nat) : Prop where
  mem : q ∈ ps
  hit : Sees ps x h s q
  unique : ∀ t ∈ C, Sees ps x h t q → t = s

structure Family (ps : Labels) (x : Seq) (h : Nat) (C : List Nat) : Prop where
  bound : ∀ t ∈ C, t < h
  cover : Covers ps x h C
  owner : ∀ t ∈ C, ∃ p, Private ps x h C t p

def Smaller (ps : Labels) (x : Seq) (h s q : Nat) :=
  ∃ l, Prime l ∧ l < q ∧ (l ∈ ps → Period (step ps l) (block x h s))

variable {ps qs : Labels} {C A : List Nat} {n h k p s t q : Nat} {x : Seq}

theorem Covers.reduce (cov : Covers ps x h C) (bd : ∀ t ∈ C, t < h) :
    ∃ A, A ⊆ C ∧ Family ps x h A := by
  generalize e : C.length = n
  induction n using Nat.strongRecOn generalizing C with
  | ind n ih =>
    subst n
    by_cases each : ∀ t ∈ C, ∃ p, Private ps x h C t p
    · exact ⟨C,List.Subset.refl _,bd,cov,each⟩
    obtain ⟨s,m,no⟩ : ∃ t ∈ C, ¬ ∃ p, Private ps x h C t p := by
      apply Classical.byContradiction
      intro imp
      exact each (fun t l => Classical.byContradiction (fun h => imp ⟨t,l,h⟩))
    let B := C.filter (fun t => t != s)
    have mem (t : Nat) : t ∈ B ↔ t ∈ C ∧ t ≠ s := by simp [B]
    have sub : B ⊆ C := fun _ h => ((mem _).mp h).1
    have shorter : B.length < C.length := by
      have a : B.Sublist C := List.filter_sublist
      apply Nat.lt_of_le_of_ne a.length_le
      intro eq
      exact ((mem s).mp (by rwa [a.eq_of_length eq])).2 rfl
    have rest : Covers ps x h B := by
      intro p mp
      obtain ⟨t,mt,det⟩ := cov p mp
      by_cases d : t = s
      · subst t
        apply Classical.byContradiction
        intro none
        exact no ⟨p,mp,det,fun j l hit =>
          Classical.byContradiction (fun ne => none ⟨j,(mem j).mpr ⟨l,ne⟩,hit⟩)⟩
      · exact ⟨t,(mem t).mpr ⟨mt,d⟩,det⟩
    obtain ⟨A,u,v⟩ := ih _ shorter rest (fun t l => bd t (sub l)) rfl
    exact ⟨A,fun _ l => sub (u l),v⟩

theorem starting_family (d : Data ps n x) (eq : n = size ps*h) (hp : 0 < h)
    (yes : Qualifies ps n x) : ∃ C, Family ps x h C := by
  subst n
  have cov : Covers ps x h (List.range h) := by
    intro p m
    have fail := yes.2 p m
    rw [step_scale m] at fail
    obtain ⟨s,l,t⟩ := detecting_cut d.cycle d.pos hp fail
    exact ⟨s,List.mem_range.mpr l,t⟩
  obtain ⟨C,_,g⟩ := cov.reduce (fun _ m => List.mem_range.mp m)
  exact ⟨C,g⟩

theorem Private.misses (a : Private ps x h C s q) (m : t ∈ C) (ne : t ≠ s) :
    Period (step ps q) (block x h t) :=
  Classical.byContradiction (fun hit => ne (a.unique t m hit))

theorem Family.some (a : Family ps x h C) (non : ps ≠ []) : ∃ s, s ∈ C := by
  cases ps with
  | nil => exact False.elim (non rfl)
  | cons p ps =>
    obtain ⟨s,m,_⟩ := a.cover _ List.mem_cons_self
    exact ⟨s,m⟩

end PR034V9
