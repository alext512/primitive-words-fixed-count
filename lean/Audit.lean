import PR034V9

/-! Consumer checks. The binary format below is defined by a list
of n words, each separately in A B*. The comparison on a signed
input is between ordinary indexed integers. -/

namespace PR034V9.Consumer
variable {α : Type} {A B : α} {n : Nat} {w : List α} {T : Labels}

def blocks (A B : α) (n : Nat) (w : List α) : Prop :=
  ∃ vs : List (List α), vs.length = n ∧ w = vs.flatten ∧
    ∀ v ∈ vs, ∃ k, v = A :: List.replicate k B

theorem split_blocks {vs : List (List α)}
    (h : ∀ v ∈ vs, ∃ k, v = A :: List.replicate k B) :
    ∃ ys : List Nat, ys.length = vs.length ∧ vs.flatten = runs A B ys := by
  induction vs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨k,rfl⟩ := h _ List.mem_cons_self
    obtain ⟨ys,e,b⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    exact ⟨k::ys,by simp [e],by rw [runs_cons,List.flatten_cons,b]; rfl⟩

theorem blocked : Form A B n w ↔ blocks A B n w := by
  constructor
  · rintro ⟨ys,rfl,rfl⟩
    refine ⟨ys.map (fun k => A :: List.replicate k B),by simp,?_,?_⟩
    · simp [runs,List.flatMap_def]
    · intro v m
      obtain ⟨k,_,e⟩ := List.mem_map.mp m
      exact ⟨k,e.symm⟩
  · rintro ⟨vs,rfl,rfl,h⟩
    exact split_blocks h

theorem exact_fixed (ne : A ≠ B) (pos : 0 < n) :
    ∃ (M : Type) (states : List M) (S : M) (rs : List (M × List (Sum M α))),
      (∀ i, i ∈ states) ∧ (∀ r ∈ rs, r.2.length ≤ 2) ∧
      ∀ v, Leftmost rs [.inl S] v ↔ blocks A B n v ∧ v ≠ [] ∧
        ¬ ∃ (u : List α) (e : Nat), 1 < e ∧ (List.replicate e u).flatten = v := by
  obtain ⟨M,⟨states,all⟩,s,rs,short,t⟩ := fixed_grammar ne pos
  refine ⟨M,states,s,rs,all,short,?_⟩
  intro v
  rw [t,← blocked]
  constructor
  · rintro ⟨⟨e,h⟩,b⟩
    exact ⟨b,e,fun ⟨u,k,l,eq⟩ => h u k l eq.symm⟩
  · rintro ⟨b,e,h⟩
    exact ⟨⟨e,fun u k l eq => h ⟨u,k,l,eq.symm⟩⟩,b⟩

theorem exact_signed (pr : Primes T) (pos : 0 < n) (div : ∀ p ∈ T, p ∣ n) :
    ∃ (M : Type) (_ : Enumerated M) (s : M) (rs : List (Production M Symbol)),
      ∀ xs : List Int, (h : xs.length = n) →
      (Leftmost rs [.inl s] (xs.flatMap unary) ↔
       0 < xs.sum ∧ ∀ p ∈ T, ∃ i : Fin n,
         xs[i.val]'(by omega) ≠ xs[(i.val+n/p)%n]'(by have := Nat.mod_lt (i.val+n/p) pos; omega)) := by
  obtain ⟨M,en,s,rs,_,t⟩ := signed_grammar pr pos div
  refine ⟨M,en,s,rs,?_⟩
  intro xs h
  change Leftmost rs [.inl s] _ ↔ _
  have eq : Leftmost rs [.inl s] (xs.flatMap unary) ↔
      onLists (0 < ·) T n (xs.flatMap unary) := t _
  rw [eq,unary_test,and_iff_right h]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  constructor
  · rintro ⟨i,l,a⟩
    rw [List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by have := Nat.mod_lt (i+n/p) pos; omega)] at a
    exact ⟨⟨i,l⟩,fun e => a (congrArg some e)⟩
  · rintro ⟨i,l⟩
    refine ⟨i.val,i.isLt,?_⟩
    rw [List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by have := Nat.mod_lt (i.val+n/p) pos; omega)]
    exact fun e => l (Option.some.inj e)

theorem one_marker (ne : A ≠ B) (k : Nat) : Q A B 1 (A :: List.replicate k B) := by
  let f := fun _ : Nat => k
  have p : Period 1 f := fun _ => rfl
  have t : Primitive (runs A B (sample 1 f)) := by
    apply (primitive_iff ne (by decide) p).mpr
    intro q m
    have low := ((directions_prime (by decide : 0 < 1)).each q m).two
    have up := Nat.le_of_dvd (by decide : 0 < 1) (directions_div (by decide) q m)
    omega
  have e : runs A B (sample 1 f) = A :: List.replicate k B := by
    change runs A B [k] = _
    simp
  exact ⟨e ▸ t,_,sample_len 1 f,e.symm⟩

theorem markers_only (A B : α) (high : 2 ≤ n) : ¬ Q A B n (List.replicate n A) := by
  intro h
  apply h.1.2 [A] n high
  clear h high
  induction n with
  | zero => rfl
  | succ k ih => rw [power_succ,List.replicate_succ]; exact congrArg (List.cons A) ih

theorem composite_accept : Q false true 4 [false,false,false,false,true] := by
  let xs := [0,0,0,1]
  have p : Period 4 (fromCycle xs) := fromCycle_per xs
  have ok : Primitive (runs false true (sample 4 (fromCycle xs))) := by
    apply (primitive_iff (by decide) (by decide) p).mpr
    intro q m
    have a := (directions_prime (by decide : 0 < 4)).each q m
    have l := a.two
    have d := directions_div (by decide : 0 < 4) q m
    have b := Nat.le_of_dvd (by decide : 0 < 4) d
    have e : q = 2 := by
      have := a.not_four
      by_cases t : q = 3
      · subst q; exact False.elim ((by decide : ¬ 3 ∣ 4) d)
      omega
    subst q
    intro shift
    exact (by decide +kernel : fromCycle [0,0,0,1] (1+4/2) ≠ fromCycle [0,0,0,1] 1) (shift 1)
  have e : sample 4 (fromCycle xs) = xs := sample_fromCycle xs
  rw [e] at ok
  exact ⟨ok,xs,rfl,rfl⟩

theorem square_reject : ¬ Q false true 4 [false,false,true,false,false,true] :=
  fun h => h.1.2 [false,false,true] 2 (by decide) rfl

theorem mixed_signs : onLists (0 < ·) [2,3] 6 ([-2,1,-1,0,4,0].flatMap unary) := by
  rw [unary_test]
  refine ⟨rfl,by decide +kernel,?_⟩
  intro p m
  simp at m
  rcases m with rfl|rfl <;> exact ⟨0,by decide,by decide +kernel⟩

theorem strict_zero : ¬ onLists (0 < ·) [] 2 ([-1,1].flatMap unary) := by
  rw [unary_test]
  intro a
  exact (by decide +kernel : ¬ 0 < ([-1,1] : List Int).sum) a.2.1

theorem proper_subset : onLists (0 < ·) [] 4 ([-1,2,-1,2].flatMap unary) ∧
    ¬ onLists (0 < ·) [2] 4 ([-1,2,-1,2].flatMap unary) := by
  rw [unary_test,unary_test]
  refine ⟨⟨rfl,by decide +kernel,by simp⟩,?_⟩
  intro a
  obtain ⟨i,l,t⟩ := a.2.2 2 List.mem_cons_self
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> exact t rfl

end PR034V9.Consumer

#check @PR034V9.Primes.size_dvd
#print axioms PR034V9.Primes.size_dvd
#check @PR034V9.step_coprime
#print axioms PR034V9.step_coprime
#check @PR034V9.step_scale
#print axioms PR034V9.step_scale
#check @PR034V9.total_box
#print axioms PR034V9.total_box
#check @PR034V9.dot_box
#print axioms PR034V9.dot_box
#check @PR034V9.tri_rows
#print axioms PR034V9.tri_rows
#check @PR034V9.tri_mix3
#print axioms PR034V9.tri_mix3
#check @PR034V9.tri_mix5
#print axioms PR034V9.tri_mix5
#check @PR034V9.tri_mix7
#print axioms PR034V9.tri_mix7
#check @PR034V9.pent_rows
#print axioms PR034V9.pent_rows
#check @PR034V9.pent_mix2
#print axioms PR034V9.pent_mix2
#check @PR034V9.pent_mix5
#print axioms PR034V9.pent_mix5
#check @PR034V9.oddPent_rows
#print axioms PR034V9.oddPent_rows
#check @PR034V9.oddPent_mix3
#print axioms PR034V9.oddPent_mix3
#check @PR034V9.oddPent_mix5
#print axioms PR034V9.oddPent_mix5
#check @PR034V9.oddPent_mix7
#print axioms PR034V9.oddPent_mix7
#check @PR034V9.seven_rows
#print axioms PR034V9.seven_rows
#check @PR034V9.seven_mix2
#print axioms PR034V9.seven_mix2
#check @PR034V9.seven_mix3
#print axioms PR034V9.seven_mix3
#check @PR034V9.seven_tail
#print axioms PR034V9.seven_tail
#check @PR034V9.Mix.stretch
#print axioms PR034V9.Mix.stretch
#check @PR034V9.Rows.stretch
#print axioms PR034V9.Rows.stretch
#check @PR034V9.seed_indices
#print axioms PR034V9.seed_indices
#check @PR034V9.Rows.lift
#print axioms PR034V9.Rows.lift
#check @PR034V9.tensor_bound
#print axioms PR034V9.tensor_bound
#check @PR034V9.tensor_budget
#print axioms PR034V9.tensor_budget
#check @PR034V9.lower_limit
#print axioms PR034V9.lower_limit
#check @PR034V9.peak_budget
#print axioms PR034V9.peak_budget
#check @PR034V9.weight_head
#print axioms PR034V9.weight_head
#check @PR034V9.weight_lemma
#print axioms PR034V9.weight_lemma
#check @PR034V9.inactive_discard
#print axioms PR034V9.inactive_discard
#check @PR034V9.choose_projection
#print axioms PR034V9.choose_projection
#check @PR034V9.isolate
#print axioms PR034V9.isolate
#check @PR034V9.Exposed.separate
#print axioms PR034V9.Exposed.separate
#check @PR034V9.orient
#print axioms PR034V9.orient
#check @PR034V9.permutation_lemma
#print axioms PR034V9.permutation_lemma
#check @PR034V9.factor_balanced
#print axioms PR034V9.factor_balanced
#check @PR034V9.tensor_weights
#print axioms PR034V9.tensor_weights
#check @PR034V9.Projection.positive
#print axioms PR034V9.Projection.positive
#check @PR034V9.choose_plain
#print axioms PR034V9.choose_plain
#check @PR034V9.choose_peak
#print axioms PR034V9.choose_peak
#check @PR034V9.diagonal
#print axioms PR034V9.diagonal
#check @PR034V9.read_tab
#print axioms PR034V9.read_tab
#check @PR034V9.tab_active_iff
#print axioms PR034V9.tab_active_iff
#check @PR034V9.inactive_equal
#print axioms PR034V9.inactive_equal
#check @PR034V9.shift_read
#print axioms PR034V9.shift_read
#check @PR034V9.detects_variation
#print axioms PR034V9.detects_variation
#check @PR034V9.stride_sum
#print axioms PR034V9.stride_sum
#check @PR034V9.orbit_sum
#print axioms PR034V9.orbit_sum
#check @PR034V9.choose_single
#print axioms PR034V9.choose_single
#check @PR034V9.choose_multi
#print axioms PR034V9.choose_multi
#check @PR034V9.OnePer.fit
#print axioms PR034V9.OnePer.fit
#check @PR034V9.mark_avoid
#print axioms PR034V9.mark_avoid
#check @PR034V9.mark_peak
#print axioms PR034V9.mark_peak
#check @PR034V9.Plan.cap_total
#print axioms PR034V9.Plan.cap_total
#check @PR034V9.Plan.gate_sound
#print axioms PR034V9.Plan.gate_sound
#check @PR034V9.Plan.ready_sign
#print axioms PR034V9.Plan.ready_sign
#check @PR034V9.Plan.single
#print axioms PR034V9.Plan.single
#check @PR034V9.Plan.multi
#print axioms PR034V9.Plan.multi
#check @PR034V9.detecting_cut
#print axioms PR034V9.detecting_cut
#check @PR034V9.Covers.reduce
#print axioms PR034V9.Covers.reduce
#check @PR034V9.Family.largest
#print axioms PR034V9.Family.largest
#check @PR034V9.Family.initial
#print axioms PR034V9.Family.initial
#check @PR034V9.lift_missing
#print axioms PR034V9.lift_missing
#check @PR034V9.Family.coarsen
#print axioms PR034V9.Family.coarsen
#check @PR034V9.Private.parent
#print axioms PR034V9.Private.parent
#check @PR034V9.lifted_focus
#print axioms PR034V9.lifted_focus
#check @PR034V9.prune
#print axioms PR034V9.prune
#check @PR034V9.fit_probe
#print axioms PR034V9.fit_probe
#check @PR034V9.Stage.extend
#print axioms PR034V9.Stage.extend
#check @PR034V9.Stage.reach
#print axioms PR034V9.Stage.reach
#check @PR034V9.Stage.route_exists
#print axioms PR034V9.Stage.route_exists
#check @PR034V9.Stage.earlier_sound
#print axioms PR034V9.Stage.earlier_sound
#check @PR034V9.mixed
#print axioms PR034V9.mixed
#check @PR034V9.mixed_zero
#print axioms PR034V9.mixed_zero
#check @PR034V9.retain_open
#print axioms PR034V9.retain_open
#check @PR034V9.Ordered.partition
#print axioms PR034V9.Ordered.partition
#check @PR034V9.Family.retains
#print axioms PR034V9.Family.retains
#check @PR034V9.Private.disjoint
#print axioms PR034V9.Private.disjoint
#check @PR034V9.pack_at
#print axioms PR034V9.pack_at
#check @PR034V9.pack_sum
#print axioms PR034V9.pack_sum
#check @PR034V9.pack_period
#print axioms PR034V9.pack_period
#check @PR034V9.portion_period
#print axioms PR034V9.portion_period
#check @PR034V9.Plan.out_sum
#print axioms PR034V9.Plan.out_sum
#check @PR034V9.Plan.out_period
#print axioms PR034V9.Plan.out_period
#check @PR034V9.Plan.valid_length
#print axioms PR034V9.Plan.valid_length
#check @PR034V9.Plan.valid_shift
#print axioms PR034V9.Plan.valid_shift
#check @PR034V9.Plan.out_reflect
#print axioms PR034V9.Plan.out_reflect
#check @PR034V9.Plan.transfer_sound
#print axioms PR034V9.Plan.transfer_sound
#check @PR034V9.Plan.transfer_cover
#print axioms PR034V9.Plan.transfer_cover
#check @PR034V9.Stage.Route.out_yes
#print axioms PR034V9.Stage.Route.out_yes
#check @PR034V9.Branch.cover
#print axioms PR034V9.Branch.cover
#check @PR034V9.Branch.sound
#print axioms PR034V9.Branch.sound
#check @PR034V9.Branch.branch_iff
#print axioms PR034V9.Branch.branch_iff
#check @PR034V9.Branch.determine
#print axioms PR034V9.Branch.determine
#check @PR034V9.Branch.finite
#print axioms PR034V9.Branch.finite
#check @PR034V9.Certificate.finite
#print axioms PR034V9.Certificate.finite
#check @PR034V9.Certificate.complete
#print axioms PR034V9.Certificate.complete
#check @PR034V9.Certificate.sound
#print axioms PR034V9.Certificate.sound
#check @PR034V9.Certificate.depth_le
#print axioms PR034V9.Certificate.depth_le
#check @PR034V9.finite_test
#print axioms PR034V9.finite_test
#check @PR034V9.Refinement.equation
#print axioms PR034V9.Refinement.equation
#check @PR034V9.Branch.Level.raw_eq
#print axioms PR034V9.Branch.Level.raw_eq
#check @PR034V9.Branch.Level.from_raw
#print axioms PR034V9.Branch.Level.from_raw
#check @PR034V9.Branch.Level.merge_eq
#print axioms PR034V9.Branch.Level.merge_eq
#check @PR034V9.Branch.Level.descend
#print axioms PR034V9.Branch.Level.descend
#check @PR034V9.Branch.Level.observed
#print axioms PR034V9.Branch.Level.observed
#check @PR034V9.Branch.Level.signal_eq
#print axioms PR034V9.Branch.Level.signal_eq
#check @PR034V9.Branch.transfer_tests
#print axioms PR034V9.Branch.transfer_tests
#check @PR034V9.Branch.finite_records
#print axioms PR034V9.Branch.finite_records
#check @PR034V9.Branch.via_record
#print axioms PR034V9.Branch.via_record
#check @PR034V9.Branch.scaled
#print axioms PR034V9.Branch.scaled
#check @PR034V9.Branch.levels_available
#print axioms PR034V9.Branch.levels_available
#check @PR034V9.Branch.implement
#print axioms PR034V9.Branch.implement
#check @PR034V9.Certificate.implement
#print axioms PR034V9.Certificate.implement
#check @PR034V9.signed_of_laws
#print axioms PR034V9.signed_of_laws
#check @PR034V9.macros
#print axioms PR034V9.macros
#check @PR034V9.CFL.union
#print axioms PR034V9.CFL.union
#check @PR034V9.CFL.join
#print axioms PR034V9.CFL.join
#check @PR034V9.CFL.many
#print axioms PR034V9.CFL.many
#check @PR034V9.CFL.transduce
#print axioms PR034V9.CFL.transduce
#check @PR034V9.CFL.subst
#print axioms PR034V9.CFL.subst
#check @PR034V9.CFL.hom
#print axioms PR034V9.CFL.hom
#check @PR034V9.CFL.inverse
#print axioms PR034V9.CFL.inverse
#check @PR034V9.CFL.filter
#print axioms PR034V9.CFL.filter
#check @PR034V9.CFL.cyclic
#print axioms PR034V9.CFL.cyclic
#check @PR034V9.Regular.join
#print axioms PR034V9.Regular.join
#check @PR034V9.Regular.repeats
#print axioms PR034V9.Regular.repeats
#check @PR034V9.first_unit
#print axioms PR034V9.first_unit
#check @PR034V9.first_return
#print axioms PR034V9.first_return
#check @PR034V9.Balance.sound
#print axioms PR034V9.Balance.sound
#check @PR034V9.Balance.complete
#print axioms PR034V9.Balance.complete
#check @PR034V9.balanced_cfl
#print axioms PR034V9.balanced_cfl
#check @PR034V9.Grow.charges
#print axioms PR034V9.Grow.charges
#check @PR034V9.Grow.mono
#print axioms PR034V9.Grow.mono
#check @PR034V9.Grow.split
#print axioms PR034V9.Grow.split
#check @PR034V9.CFL.grow
#print axioms PR034V9.CFL.grow
#check @PR034V9.enc_value
#print axioms PR034V9.enc_value
#check @PR034V9.enc_unique
#print axioms PR034V9.enc_unique
#check @PR034V9.Regular.sign
#print axioms PR034V9.Regular.sign
#check @PR034V9.Regular.format
#print axioms PR034V9.Regular.format
#check @PR034V9.enc_spin
#print axioms PR034V9.enc_spin
#check @PR034V9.Grouping.owner_eq
#print axioms PR034V9.Grouping.owner_eq
#check @PR034V9.Grouping.expanded
#print axioms PR034V9.Grouping.expanded
#check @PR034V9.Grouping.grow_tape
#print axioms PR034V9.Grouping.grow_tape
#check @PR034V9.Grouping.grow_iff
#print axioms PR034V9.Grouping.grow_iff
#check @PR034V9.CF.congr
#print axioms PR034V9.CF.congr
#check @PR034V9.CF.positive
#print axioms PR034V9.CF.positive
#check @PR034V9.CF.union
#print axioms PR034V9.CF.union
#check @PR034V9.CF.restrict
#print axioms PR034V9.CF.restrict
#check @PR034V9.CF.rotate
#print axioms PR034V9.CF.rotate
#check @PR034V9.CF.pull
#print axioms PR034V9.CF.pull
#check @PR034V9.grammar_laws
#print axioms PR034V9.grammar_laws
#check @PR034V9.signed_slots
#print axioms PR034V9.signed_slots
#check @PR034V9.Frame.recover
#print axioms PR034V9.Frame.recover
#check @PR034V9.Frame.applied
#print axioms PR034V9.Frame.applied
#check @PR034V9.Frame.read_all
#print axioms PR034V9.Frame.read_all
#check @PR034V9.CF.render
#print axioms PR034V9.CF.render
#check @PR034V9.CF.signed
#print axioms PR034V9.CF.signed
#check @PR034V9.signed
#print axioms PR034V9.signed
#check @PR034V9.Period.failed
#print axioms PR034V9.Period.failed
#check @PR034V9.sample_mul
#print axioms PR034V9.sample_mul
#check @PR034V9.period_of_power
#print axioms PR034V9.period_of_power
#check @PR034V9.onLists_iff
#print axioms PR034V9.onLists_iff
#check @PR034V9.signed_lists
#print axioms PR034V9.signed_lists
#check @PR034V9.signed_negative
#print axioms PR034V9.signed_negative
#check @PR034V9.signed_nonzero
#print axioms PR034V9.signed_nonzero
#check @PR034V9.runs_root
#print axioms PR034V9.runs_root
#check @PR034V9.runs_power
#print axioms PR034V9.runs_power
#check @PR034V9.runs_injective
#print axioms PR034V9.runs_injective
#check @PR034V9.prime_factor
#print axioms PR034V9.prime_factor
#check @PR034V9.repetition_shift
#print axioms PR034V9.repetition_shift
#check @PR034V9.shift_power
#print axioms PR034V9.shift_power
#check @PR034V9.primitive_iff
#print axioms PR034V9.primitive_iff
#check @PR034V9.count_test
#print axioms PR034V9.count_test
#check @PR034V9.fixed_count
#print axioms PR034V9.fixed_count
#check @PR034V9.fixed_explicit
#print axioms PR034V9.fixed_explicit
#check @PR034V9.Grammar.listed
#print axioms PR034V9.Grammar.listed
#check @PR034V9.Grammar.generate
#print axioms PR034V9.Grammar.generate
#check @PR034V9.Grammar.parse_path
#print axioms PR034V9.Grammar.parse_path
#check @PR034V9.Grammar.leftmost_iff
#print axioms PR034V9.Grammar.leftmost_iff
#check @PR034V9.CFL.present
#print axioms PR034V9.CFL.present
#check @PR034V9.unary_injective
#print axioms PR034V9.unary_injective
#check @PR034V9.unary_test
#print axioms PR034V9.unary_test
#check @PR034V9.signed_grammar
#print axioms PR034V9.signed_grammar
#check @PR034V9.fixed_grammar
#print axioms PR034V9.fixed_grammar
#check @PR034V9.Consumer.split_blocks
#print axioms PR034V9.Consumer.split_blocks
#check @PR034V9.Consumer.blocked
#print axioms PR034V9.Consumer.blocked
#check @PR034V9.Consumer.exact_fixed
#print axioms PR034V9.Consumer.exact_fixed
#check @PR034V9.Consumer.exact_signed
#print axioms PR034V9.Consumer.exact_signed
#check @PR034V9.Consumer.one_marker
#print axioms PR034V9.Consumer.one_marker
#check @PR034V9.Consumer.markers_only
#print axioms PR034V9.Consumer.markers_only
#check @PR034V9.Consumer.composite_accept
#print axioms PR034V9.Consumer.composite_accept
#check @PR034V9.Consumer.square_reject
#print axioms PR034V9.Consumer.square_reject
#check @PR034V9.Consumer.mixed_signs
#print axioms PR034V9.Consumer.mixed_signs
#check @PR034V9.Consumer.strict_zero
#print axioms PR034V9.Consumer.strict_zero
#check @PR034V9.Consumer.proper_subset
#print axioms PR034V9.Consumer.proper_subset
