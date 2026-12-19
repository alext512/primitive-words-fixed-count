import PR034V9.Marks

/-! The terminal gate sees structural data and signs of CLOSED
block sums only. Privacy and earlier sign invariance are absent. -/

namespace PR034V9
def signs (s : Seq) : Seq := fun i => Int.sign (s i)
def ones : Seq := fun _ => 1

structure Plan where
  chosen : Labels
  w : Seq
  mark : Mask

namespace Plan

structure Valid (ps : Labels) (a : Plan) : Prop where
  primes : Primes a.chosen
  sub : a.chosen ⊆ ps
  progress : ∃ q, q ∈ a.chosen
  wper : Period (size a.chosen) a.w
  oper : Period (size a.chosen) a.mark
  nz : ∀ i, a.w i ≠ 0
  finite : ∀ i, (a.w i).natAbs ≤ budget ps

def Gate (ps : Labels) (a : Plan) (v : Seq) : Prop :=
  (∃ q, a.chosen = [q] ∧ a.w = ones ∧
    ∃ i, i < size ps ∧ a.mark i = false ∧ a.mark (i+step ps q) = false ∧
      signs v i ≠ signs v (i+step ps q)) ∨
  ((∀ p ∈ a.chosen, ∀ i, total p (fun t => a.w (i+t*step ps p)) = 0) ∧
   (∀ i, i < size ps → a.mark i = false → 0 < v i) ∧
   (a.mark = Shut ∨
    ∃ K : Int, 0 < K ∧ K ≤ 48 + 4*(size ps : Int) ∧
        (∀ i, a.w i ≤ K) ∧ (∀ i, a.mark i = true → a.w i = K)))

variable {ps : Labels} {p q i : Nat} {s v w : Seq} {a : Plan} {K : Int}

theorem Valid.wcycle (h : Valid ps a) : Period (size ps) a.w :=
  h.wper.by_dvd (h.primes.size_dvd h.sub)

theorem Valid.ocycle (h : Valid ps a) : Period (size ps) a.mark :=
  h.oper.by_dvd (h.primes.size_dvd h.sub)

theorem Valid.wstep (h : Valid ps a) (pr : Primes ps) (m : p ∈ Rem ps a.chosen) :
    Period (step ps p) a.w :=
  h.wper.by_dvd (step_sub pr (mem_rem.mp m).1 h.primes h.sub (mem_rem.mp m).2)

theorem Valid.ostep (h : Valid ps a) (pr : Primes ps) (m : p ∈ Rem ps a.chosen) :
    Period (step ps p) a.mark :=
  h.oper.by_dvd (step_sub pr (mem_rem.mp m).1 h.primes h.sub (mem_rem.mp m).2)

theorem Valid.shorter (h : Valid ps a) : (Rem ps a.chosen).length < ps.length := by
  obtain ⟨_,m⟩ := h.progress
  exact rem_shorter (h.sub m) m

theorem plain_total (b : Nat) (v : Seq) : weighted b v ones = total b v := by
  simp [weighted,ones]

theorem annihilate (m : p ∈ ps) (line : ∀ i, total p (fun t => w (i+t*step ps p)) = 0)
    (per : Period (step ps p) v) : weighted (size ps) v w = 0 := by
  unfold weighted
  rw [← step_factor m,total_product]
  apply total_vanish
  intro i _
  have e (t : Nat) : v (i+t*step ps p) = v i := by
    rw [Nat.mul_comm t,per.multiple]
  simp only [e,total_left,line,Int.mul_zero]

theorem cap_total (high : ∀ i, a.w i ≤ K) (kept : ∀ i, a.mark i = true → a.w i = K)
    (closed : ∀ i, i < size ps → a.mark i = false → 0 < v i) :
    weighted (size ps) v a.w ≤ total (size ps) v * K := by
  unfold weighted
  rw [← total_right]
  apply total_le
  intro i l
  cases h : a.mark i with
  | false => exact Int.mul_le_mul_of_nonneg_left (high i) (Int.le_of_lt (closed i l h))
  | true => rw [kept _ h]; exact Int.le_refl _

theorem gate_sound (pr : Primes ps) (h : Valid ps a) (yes : Gate ps a v)
    (pos : 0 < weighted (size ps) v a.w) :
    0 < total (size ps) v ∧ ∀ p ∈ a.chosen, ¬ Period (step ps p) v := by
  rcases yes with ⟨q,eq,one,i,_,_,_,diff⟩|⟨lines,closed,z⟩
  · rw [one,plain_total] at pos
    refine ⟨pos,?_⟩
    intro p m per
    rw [eq,List.mem_singleton] at m
    subst p
    exact diff (congrArg Int.sign (per i).symm)
  · refine ⟨?_,fun p m per => (Int.ne_of_gt pos) (annihilate (h.sub m) (lines p m) per)⟩
    rcases z with shut|⟨K,k,_,high,kept⟩
    · have hp : Positive v 0 (size ps) :=
        fun i l => by rw [Nat.zero_add]; exact closed i l (by rw [shut]; rfl)
      exact hp.strict pr.pos
    · have le := cap_total high kept closed
      apply Classical.byContradiction
      intro no
      have t := Int.mul_le_mul_of_nonneg_right
        (show total (size ps) v ≤ 0 by omega) (Int.le_of_lt k)
      rw [Int.zero_mul] at t
      omega

end Plan

end PR034V9
