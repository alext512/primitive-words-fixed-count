import PR034V9.Fit
import PR034V9.Transfer

/-! A final blocking, the nested levels of earlier comparisons, and
the separation between their structural and input-dependent facts. -/

namespace PR034V9

structure Stage where
  ps : Labels
  h : Nat
  s : Nat
  a : Plan

def Nested (ds : List Nat) (h : Nat) : Prop :=
  (∀ d ∈ ds, 0 < d ∧ d ∣ h) ∧ ds.Pairwise (· ∣ ·)

namespace Stage

def view (z : Stage) (x : Seq) : Seq := block x z.h z.s
def next (z : Stage) := Rem z.ps z.a.chosen

structure Shape (T : Labels) (n : Nat) (z : Stage) (ds : List Nat) : Prop where
  primes : Primes z.ps
  sub : z.ps ⊆ T
  hp : 0 < z.h
  length : n = size z.ps * z.h
  anchor : z.s < z.h
  valid : z.a.Valid z.ps
  levels : Nested ds z.h
  bound : ds.length ≤ T.length

def Earlier (T : Labels) (n : Nat) (z : Stage) (ds : List Nat) (x : Seq) :=
  ∀ p ∈ T, p ∉ z.ps → ∃ d ∈ ds, Probe n z.h z.s d p z.a.mark x

def Check (T : Labels) (n : Nat) (z : Stage) (ds : List Nat) (x : Seq) :=
  Earlier T n z ds x ∧ z.a.Gate z.ps (z.view x)

structure EndAt (x : Seq) (z : Stage) (C : List Nat) (q : Nat) : Prop where
  family : Family z.ps x z.h C
  selected : z.s ∈ C
  ready : Plan.Ready z.ps q (z.view x) z.a
  terminal : ((∀ t ∈ C, t = z.s) ∧ z.a.mark = Shut) ∨
    (Private z.ps x z.h C z.s q ∧ 3 ≤ q ∧ OnePer z.ps q z.a.mark)

structure Route (T : Labels) (n : Nat) (x : Seq) (z : Stage) (ds : List Nat)
    (C : List Nat) (q : Nat) : Prop where
  structural : Shape T n z ds
  earlier : Earlier T n z ds x
  last : EndAt x z C q

def Aligned (h s : Nat) (z : Stage) (ds : List Nat) :=
  h ∣ z.h ∧ z.s%h = s ∧ ∀ d ∈ ds, h ∣ d

variable {T ps qs : Labels} {n h s q p L u : Nat} {C B ds : List Nat}
  {x : Seq} {z : Stage} {a : Plan}

theorem EndAt.fit (e : EndAt x z C q) : CanFit z.ps q z.a.mark :=
  e.terminal.imp And.right And.right

theorem EndAt.mem (e : EndAt x z C q) : q ∈ z.ps :=
  e.ready.valid.sub e.ready.hit

theorem label_length (h : ps.Nodup) (sub : ps ⊆ T) : ps.length ≤ T.length := by
  induction ps generalizing T with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp h
    have e := (List.perm_cons_erase (sub List.mem_cons_self)).length_eq
    have a : ps ⊆ T.erase p := by
      intro q m
      have ne : q ≠ p := fun d => notin (d ▸ m)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ m))
    have := ih tail a
    simp only [List.length_cons] at e ⊢
    omega

theorem Shape.next_shorter (h : Shape T n z ds) : z.next.length < T.length :=
  Nat.lt_of_lt_of_le h.valid.shorter (label_length h.primes.unique h.sub)

theorem earlier_sound (h : Shape T n z ds) (ok : Earlier T n z ds x)
    (rest : Qualifies z.ps n x) : Qualifies T n x := by
  refine ⟨rest.1,fun p m => ?_⟩
  by_cases now : p ∈ z.ps
  · exact rest.2 p now
  obtain ⟨d,l,test⟩ := ok p m now
  have div : z.h ∣ n := h.length.symm ▸ Nat.dvd_mul_left _ _
  exact probe_sound (Nat.dvd_trans (h.levels.1 d l).2 div) test

theorem EndAt.base (e : EndAt x z C q) (pr : Primes z.ps) (hp : 0 < z.h)
    (eq : n = size z.ps*z.h) :
    Route z.ps n x z [] C q ∧ Aligned z.h z.s z [] := by
  have l := e.family.bound _ e.selected
  exact ⟨⟨⟨pr,List.Subset.refl _,hp,eq,l,e.ready.valid,by simp [Nested],by simp⟩,
    fun _ m out => False.elim (out m),e⟩,Nat.dvd_refl _,Nat.mod_eq_of_lt l,by simp⟩

end Stage

end PR034V9
