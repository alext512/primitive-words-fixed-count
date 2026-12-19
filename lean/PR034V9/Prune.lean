import PR034V9.Lift

/-! One coarsening step. Keep exactly the directions undetected
by the sign pattern, including q, and restart on allowed lifts. -/

namespace PR034V9

structure Pruned (ps : Labels) (x : Seq) (h s : Nat) (qs : Labels) (L : Nat)
    (B : List Nat) (u : Nat) : Prop where
  primes : Primes qs
  sub : qs ⊆ ps
  non : qs ≠ []
  shorter : qs.length < ps.length
  retained : ∀ p ∈ ps, p ∈ qs ↔ Period (step ps p) (signs (block x h s))
  pos : 0 < L
  size_eq : size ps = size qs*L
  aligned : u%h = s
  family : Family qs x (L*h) B
  focus : Focus qs x (L*h) B u

variable {ps qs : Labels} {C : List Nat} {n h s q : Nat} {x : Seq}

theorem prune (pr : Primes ps) (cyc : Period (size ps*h) x)
    (a : Family ps x h C) (old : Private ps x h C s q) (small : Smaller ps x h s q)
    (var : Varies (signs (block x h s))) (quiet : Period (step ps q) (signs (block x h s))) :
    ∃ qs L B u, Pruned ps x h s qs L B u := by
  classical
  let keep := fun p => decide (Period (step ps p) (signs (block x h s)))
  let qs := ps.filter keep
  have sub : qs ⊆ ps := fun _ m => (List.mem_filter.mp m).1
  have k := pr.filter keep
  have mem (p : Nat) (m : p ∈ ps) :
      p ∈ qs ↔ Period (step ps p) (signs (block x h s)) := by
    simp [qs,keep,m]
  have yes := (mem q old.mem).mpr quiet
  have shorter : qs.length < ps.length := by
    obtain ⟨p,m,d⟩ := detects_variation pr (block_period cyc s).signs var
    have e : qs.Sublist ps := List.filter_sublist
    apply Nat.lt_of_le_of_ne e.length_le
    intro same
    exact d ((mem p m).mp (by rwa [e.eq_of_length same]))
  obtain ⟨L,eq⟩ := k.size_dvd sub
  have lp : 0 < L := by
    have p := pr.pos
    cases L with
    | zero => simp [eq] at p
    | succ _ => omega
  obtain ⟨B,all,b⟩ := a.coarsen pr cyc eq lp sub
  obtain ⟨u,t,focus⟩ := lifted_focus old small eq k sub yes all b
  exact ⟨qs,L,B,u,k,sub,(fun no => by rw [no] at yes; cases yes),
    shorter,mem,lp,eq,t,b,focus⟩

end PR034V9
