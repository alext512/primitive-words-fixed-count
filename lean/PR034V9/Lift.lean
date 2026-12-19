import PR034V9.Largest

/-! A retained direction survives at some lift. A missed one stays
missed at every lift. This holds for any sublist of directions. -/

namespace PR034V9

def lifts (C : List Nat) (h L : Nat) :=
  (List.range (L*h)).filter (fun t => C.contains (t%h))

variable {ps qs : Labels} {C B : List Nat} {n h s t p q L : Nat} {x : Seq}

@[simp] theorem mem_lifts : t ∈ lifts C h L ↔ t < L*h ∧ t%h ∈ C := by
  simp [lifts]

theorem step_coarser (eq : size ps = size qs*L) (m : p ∈ qs) :
    step ps p = step qs p * L := by
  rw [step,eq,step_scale m]

theorem lift_missing (eq : size ps = size qs*L) (m : p ∈ qs)
    (miss : Period (step ps p) (block x h (t%h))) :
    Period (step qs p) (block x (L*h) t) := by
  rw [step_coarser eq m] at miss
  have a := block_period miss (t/h)
  rw [block_compose,Nat.add_comm (t/h*h),Nat.mod_add_div'] at a
  exact a

theorem lift_detect (pr : Primes ps) (cyc : Period (size ps*h) x)
    (eq : size ps = size qs*L) (lp : 0 < L) (m : p ∈ qs) (l : s < h)
    (det : Sees ps x h s p) :
    ∃ t, t < L*h ∧ t%h = s ∧ Sees qs x (L*h) t p := by
  unfold Sees at det
  rw [step_coarser eq m] at det
  obtain ⟨j,a,k⟩ := detecting_cut (block_period cyc s) pr.pos lp det
  rw [block_compose] at k
  refine ⟨j*h+s,?_,?_,k⟩
  · have le := Nat.mul_le_mul_right h (show j+1 ≤ L from a)
    rw [Nat.succ_mul] at le
    omega
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l]

theorem Family.coarsen (fam : Family ps x h C) (pr : Primes ps)
    (cyc : Period (size ps*h) x) (eq : size ps = size qs*L)
    (lp : 0 < L) (sub : qs ⊆ ps) :
    ∃ B, B ⊆ lifts C h L ∧ Family qs x (L*h) B := by
  have cov : Covers qs x (L*h) (lifts C h L) := by
    intro p m
    obtain ⟨s,a,b⟩ := fam.cover _ (sub m)
    obtain ⟨t,l,r,k⟩ := lift_detect pr cyc eq lp m (fam.bound _ a) b
    exact ⟨t,mem_lifts.mpr ⟨l,r.symm ▸ a⟩,k⟩
  exact cov.reduce (fun _ m => (mem_lifts.mp m).1)

theorem Private.parent (old : Private ps x h C s q) (eq : size ps = size qs*L)
    (m : q ∈ qs) (a : t ∈ lifts C h L) (d : Sees qs x (L*h) t q) : t%h = s :=
  old.unique _ (mem_lifts.mp a).2 (fun drop => d (lift_missing eq m drop))

theorem lifted_focus (old : Private ps x h C s q) (small : Smaller ps x h s q)
    (eq : size ps = size qs*L) (pr : Primes qs) (sub : qs ⊆ ps) (m : q ∈ qs)
    (all : B ⊆ lifts C h L) (fam : Family qs x (L*h) B) :
    ∃ u, u%h = s ∧ Focus qs x (L*h) B u := by
  obtain ⟨t,b,d⟩ := fam.cover _ m
  have up := old.parent eq m (all b) d
  obtain ⟨u,a,r,p,e,k⟩ := fam.largest pr (fun j => j%h = s) ⟨t,b,up⟩
  refine ⟨u,r,a,.inr ?_⟩
  rcases k with only|missing
  · have tu := only t b up
    subst t
    obtain ⟨l,pl,lt,no⟩ := small
    refine ⟨q,⟨m,d,fun j v hit => only j v (old.parent eq m (all v) hit)⟩,
      l,pl,lt,fun ml => ?_⟩
    exact lift_missing eq ml (by rw [r]; exact no (sub ml))
  · exact ⟨p,e,missing⟩

end PR034V9
