import PR034V9.Cover

/-! The largest private label among the permitted boundaries.
When there is more than one such boundary, a smaller missing prime
is supplied by one of the others. -/

namespace PR034V9

structure Focus (ps : Labels) (x : Seq) (h : Nat) (C : List Nat) (s : Nat) : Prop where
  mem : s ∈ C
  option : (∀ t ∈ C, t = s) ∨ ∃ q, Private ps x h C s q ∧ Smaller ps x h s q

variable {ps : Labels} {C : List Nat} {n h s q : Nat} {x : Seq} {P : Nat → Prop}

theorem bounded_max (ex : ∃ k, P k) (bd : ∀ k, P k → k ≤ n) :
    ∃ k, P k ∧ ∀ j, P j → j ≤ k := by
  induction n with
  | zero =>
    obtain ⟨k,h⟩ := ex
    exact ⟨k,h,fun j a => Nat.le_trans (bd j a) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,bd⟩
    · exact ih (fun k a => by
        have := bd k a
        have ne : k ≠ n+1 := fun e => h (e ▸ a)
        omega)

theorem Family.largest (a : Family ps x h C) (pr : Primes ps) (permit : Nat → Prop)
    (ex : ∃ t ∈ C, permit t) :
    ∃ s ∈ C, permit s ∧ ∃ q, Private ps x h C s q ∧
      ((∀ t ∈ C, permit t → t = s) ∨ Smaller ps x h s q) := by
  let R := fun p => ∃ t ∈ C, permit t ∧ Private ps x h C t p
  have yes : ∃ p, R p := by
    obtain ⟨t,m,k⟩ := ex
    obtain ⟨p,e⟩ := a.owner _ m
    exact ⟨p,t,m,k,e⟩
  have bd (p : Nat) (b : R p) : p ≤ size ps := by
    obtain ⟨_,_,_,d⟩ := b
    exact Nat.le_of_dvd pr.pos (mem_divides d.mem)
  obtain ⟨q,⟨s,m,k,d⟩,high⟩ := bounded_max yes bd
  refine ⟨s,m,k,q,d,?_⟩
  by_cases other : ∃ t ∈ C, permit t ∧ t ≠ s
  · obtain ⟨t,l,v,ne⟩ := other
    obtain ⟨p,e⟩ := a.owner _ l
    have le := high p ⟨t,l,v,e⟩
    have dif : p ≠ q := by
      intro eq
      subst p
      exact ne (d.unique t l e.hit)
    exact .inr ⟨p,pr.each _ e.mem,by omega,fun _ => e.misses m (Ne.symm ne)⟩
  · exact .inl (fun t l v => Classical.byContradiction (fun ne => other ⟨t,l,v,ne⟩))

theorem Family.initial (a : Family ps x h C) (pr : Primes ps) (non : ps ≠ []) :
    ∃ s, Focus ps x h C s := by
  obtain ⟨t,l⟩ := a.some non
  obtain ⟨s,m,_,q,d,k⟩ := a.largest pr (fun _ => True) ⟨t,l,trivial⟩
  exact ⟨s,m,k.imp (fun one i r => one i r trivial) (fun small => ⟨q,d,small⟩)⟩

end PR034V9
