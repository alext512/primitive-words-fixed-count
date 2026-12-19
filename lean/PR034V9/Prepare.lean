import PR034V9.Rule

/-! Produce a plan. The assertions in Ready other than valid and gate
are used for coverage. They are never additional accepting tests. -/

namespace PR034V9
variable {ps ss : Labels} {p q l i : Nat} {s v w : Seq} {K : Int}

theorem Period.signs (per : Period p v) : Period p (signs v) :=
  fun i => congrArg Int.sign (per i)

theorem Period.bounded {α : Sort u} {f : Nat → α} (per : Period p f)
    (pos : 0 < p) (h : ¬ Period q f) : ∃ i, i < p ∧ f i ≠ f (i+q) := by
  apply Classical.byContradiction
  intro no
  apply h
  intro i
  have t := (per.offset q).modulo i
  exact Eq.symm ((per.modulo i).symm.trans
    ((Classical.byContradiction (fun bad => no ⟨_,Nat.mod_lt i pos,bad⟩)).trans t))

theorem all_positive (pos : 0 < total p v) (same : ¬ Varies (signs v)) (i : Nat) :
    0 < v i := by
  obtain ⟨j,_,t⟩ := total_pos pos
  have eq : signs v j = signs v i := Classical.byContradiction (fun ne => same ⟨j,i,ne⟩)
  unfold signs at eq
  exact Int.pos_of_sign_eq_one (eq.symm.trans (Int.sign_eq_one_of_pos t))

namespace Plan

structure Ready (ps : Labels) (q : Nat) (v : Seq) (a : Plan) : Prop where
  valid : Valid ps a
  gate : Gate ps a v
  pos : 0 < weighted (size ps) v a.w
  hit : q ∈ a.chosen
  seen : ∀ p ∈ a.chosen, ¬ Period (step ps p) v

variable {a : Plan} {o : Mask}

theorem ready_sign (pr : Primes ps) (m : q ∈ ps)
    (pos : 0 < total (size ps) v) (l : i < size ps)
    (ne : signs v i ≠ signs v (i+step ps q)) (per : Period q o)
    (a : o i = false) (b : o (i+step ps q) = false) :
    Ready ps q v ⟨[q],ones,o⟩ := by
  have unit : Primes [q] := ⟨by simpa using pr.each _ m,by simp⟩
  have one : Period (size [q]) o := by simpa [size] using per
  refine ⟨⟨unit,?_,⟨q,List.mem_cons_self⟩,fun _ => rfl,one,fun _ => Int.one_ne_zero,?_⟩,
    .inl ⟨q,rfl,rfl,i,l,a,b,ne⟩,?_,List.mem_cons_self,?_⟩
  · intro j h
    exact (List.mem_singleton.mp h).symm ▸ m
  · intro j
    exact pr.budget_pos
  · exact (plain_total _ _).symm ▸ pos
  · intro j h e
    have d : j = q := List.mem_singleton.mp h
    subst j
    exact ne (e.signs i).symm

theorem ready_weights (d : Selection ps q v ss w) (positive : ∀ i, 0 < v i)
    (op : Period (size ss) o)
    (mode : o = Shut ∨ ∃ K : Int, 0 < K ∧ K ≤ 48 + 4*(size ps : Int) ∧
        (∀ i, w i ≤ K) ∧ (∀ i, o i = true → w i = K)) :
    Ready ps q v ⟨ss,w,o⟩ :=
  ⟨⟨d.valid.primes,d.valid.sub,⟨_,d.hit⟩,d.valid.period,op,d.valid.nz,d.valid.finite⟩,
    .inr ⟨d.valid.zero,fun i _ _ => positive i,mode⟩,d.pos,d.hit,d.detected⟩

theorem single (pr : Primes ps) (non : ps ≠ []) (cyc : Period (size ps) v)
    (pos : 0 < total (size ps) v) (all : ∀ p ∈ ps, ¬ Period (step ps p) v) :
    ∃ q a, Ready ps q v a ∧ a.mark = Shut := by
  by_cases var : Varies (signs v)
  · obtain ⟨q,m,det⟩ := detects_variation pr cyc.signs var
    obtain ⟨i,l,ne⟩ := cyc.signs.bounded pr.pos det
    exact ⟨q,_,ready_sign pr m pos l ne (o := Shut) (fun _ => rfl) rfl rfl,rfl⟩
  · obtain ⟨q,m⟩ : ∃ q, q ∈ ps := by
      cases ps with
      | nil => exact False.elim (non rfl)
      | cons q _ => exact ⟨q,List.mem_cons_self⟩
    obtain ⟨ss,w,d⟩ := choose_single pr cyc m (all q m)
    exact ⟨q,_,ready_weights d (all_positive pos var) (o := Shut)
      (fun _ => rfl) (.inl rfl),rfl⟩

theorem multi (pr : Primes ps) (cyc : Period (size ps) v) (pos : 0 < total (size ps) v)
    (m : q ∈ ps) (det : ¬ Period (step ps q) v)
    (small : Prime l) (lt : l < q) (absent : l ∈ ps → Period (step ps l) v)
    (stop : ¬ Period (step ps q) (signs v) ∨ ¬ Varies (signs v)) :
    ∃ a, Ready ps q v a ∧ OnePer ps q a.mark := by
  have := small.two
  rcases stop with changed|flat
  · obtain ⟨i,d,ne⟩ := cyc.signs.bounded pr.pos changed
    obtain ⟨o,per,a,b,c⟩ := mark_avoid pr m (by omega) i (i+step ps q)
    exact ⟨_,ready_sign pr m pos d ne per b c,a⟩
  · obtain ⟨ss,w,K,h,k,bd,pk⟩ := choose_multi pr cyc m det small lt absent
    have le := Nat.le_of_dvd pr.pos (mem_divides m)
    obtain ⟨o,per,a,b⟩ := mark_peak pr h.valid.primes h.valid.sub h.hit h.valid.period pk
    exact ⟨_,ready_weights h (all_positive pos flat) per (.inr ⟨K,k,by omega,pk.1,b⟩),a⟩

end Plan

end PR034V9
