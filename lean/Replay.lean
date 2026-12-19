import Lean.Replay

/-! Audit executable, separate from the proof imports. Extract the dependency
closure of all project theorems, reject unexpected axioms and replay the proof
declarations in a fresh kernel environment. -/

open Lean

def targets : List Name := [
  `PR034V9.Primes.size_dvd,
  `PR034V9.step_coprime,
  `PR034V9.step_scale,
  `PR034V9.total_box,
  `PR034V9.dot_box,
  `PR034V9.tri_rows,
  `PR034V9.tri_mix3,
  `PR034V9.tri_mix5,
  `PR034V9.tri_mix7,
  `PR034V9.pent_rows,
  `PR034V9.pent_mix2,
  `PR034V9.pent_mix5,
  `PR034V9.oddPent_rows,
  `PR034V9.oddPent_mix3,
  `PR034V9.oddPent_mix5,
  `PR034V9.oddPent_mix7,
  `PR034V9.seven_rows,
  `PR034V9.seven_mix2,
  `PR034V9.seven_mix3,
  `PR034V9.seven_tail,
  `PR034V9.Mix.stretch,
  `PR034V9.Rows.stretch,
  `PR034V9.seed_indices,
  `PR034V9.Rows.lift,
  `PR034V9.tensor_bound,
  `PR034V9.tensor_budget,
  `PR034V9.lower_limit,
  `PR034V9.peak_budget,
  `PR034V9.weight_head,
  `PR034V9.weight_lemma,
  `PR034V9.inactive_discard,
  `PR034V9.choose_projection,
  `PR034V9.isolate,
  `PR034V9.Exposed.separate,
  `PR034V9.orient,
  `PR034V9.permutation_lemma,
  `PR034V9.factor_balanced,
  `PR034V9.tensor_weights,
  `PR034V9.Projection.positive,
  `PR034V9.choose_plain,
  `PR034V9.choose_peak,
  `PR034V9.diagonal,
  `PR034V9.read_tab,
  `PR034V9.tab_active_iff,
  `PR034V9.inactive_equal,
  `PR034V9.shift_read,
  `PR034V9.detects_variation,
  `PR034V9.stride_sum,
  `PR034V9.orbit_sum,
  `PR034V9.choose_single,
  `PR034V9.choose_multi,
  `PR034V9.OnePer.fit,
  `PR034V9.mark_avoid,
  `PR034V9.mark_peak,
  `PR034V9.Plan.cap_total,
  `PR034V9.Plan.gate_sound,
  `PR034V9.Plan.ready_sign,
  `PR034V9.Plan.single,
  `PR034V9.Plan.multi,
  `PR034V9.detecting_cut,
  `PR034V9.Covers.reduce,
  `PR034V9.Family.largest,
  `PR034V9.Family.initial,
  `PR034V9.lift_missing,
  `PR034V9.Family.coarsen,
  `PR034V9.Private.parent,
  `PR034V9.lifted_focus,
  `PR034V9.prune,
  `PR034V9.fit_probe,
  `PR034V9.Stage.extend,
  `PR034V9.Stage.reach,
  `PR034V9.Stage.route_exists,
  `PR034V9.Stage.earlier_sound,
  `PR034V9.mixed,
  `PR034V9.mixed_zero,
  `PR034V9.retain_open,
  `PR034V9.Ordered.partition,
  `PR034V9.Family.retains,
  `PR034V9.Private.disjoint,
  `PR034V9.pack_at,
  `PR034V9.pack_sum,
  `PR034V9.pack_period,
  `PR034V9.portion_period,
  `PR034V9.Plan.out_sum,
  `PR034V9.Plan.out_period,
  `PR034V9.Plan.valid_length,
  `PR034V9.Plan.valid_shift,
  `PR034V9.Plan.out_reflect,
  `PR034V9.Plan.transfer_sound,
  `PR034V9.Plan.transfer_cover,
  `PR034V9.Stage.Route.out_yes,
  `PR034V9.Branch.cover,
  `PR034V9.Branch.sound,
  `PR034V9.Branch.branch_iff,
  `PR034V9.Branch.determine,
  `PR034V9.Branch.finite,
  `PR034V9.Certificate.finite,
  `PR034V9.Certificate.complete,
  `PR034V9.Certificate.sound,
  `PR034V9.Certificate.depth_le,
  `PR034V9.finite_test,
  `PR034V9.Refinement.equation,
  `PR034V9.Branch.Level.raw_eq,
  `PR034V9.Branch.Level.from_raw,
  `PR034V9.Branch.Level.merge_eq,
  `PR034V9.Branch.Level.descend,
  `PR034V9.Branch.Level.observed,
  `PR034V9.Branch.Level.signal_eq,
  `PR034V9.Branch.transfer_tests,
  `PR034V9.Branch.finite_records,
  `PR034V9.Branch.via_record,
  `PR034V9.Branch.scaled,
  `PR034V9.Branch.levels_available,
  `PR034V9.Branch.implement,
  `PR034V9.Certificate.implement,
  `PR034V9.signed_of_laws,
  `PR034V9.macros,
  `PR034V9.CFL.union,
  `PR034V9.CFL.join,
  `PR034V9.CFL.many,
  `PR034V9.CFL.transduce,
  `PR034V9.CFL.subst,
  `PR034V9.CFL.hom,
  `PR034V9.CFL.inverse,
  `PR034V9.CFL.filter,
  `PR034V9.CFL.cyclic,
  `PR034V9.Regular.join,
  `PR034V9.Regular.repeats,
  `PR034V9.first_unit,
  `PR034V9.first_return,
  `PR034V9.Balance.sound,
  `PR034V9.Balance.complete,
  `PR034V9.balanced_cfl,
  `PR034V9.Grow.charges,
  `PR034V9.Grow.mono,
  `PR034V9.Grow.split,
  `PR034V9.CFL.grow,
  `PR034V9.enc_value,
  `PR034V9.enc_unique,
  `PR034V9.Regular.sign,
  `PR034V9.Regular.format,
  `PR034V9.enc_spin,
  `PR034V9.Grouping.owner_eq,
  `PR034V9.Grouping.expanded,
  `PR034V9.Grouping.grow_tape,
  `PR034V9.Grouping.grow_iff,
  `PR034V9.CF.congr,
  `PR034V9.CF.positive,
  `PR034V9.CF.union,
  `PR034V9.CF.restrict,
  `PR034V9.CF.rotate,
  `PR034V9.CF.pull,
  `PR034V9.grammar_laws,
  `PR034V9.signed_slots,
  `PR034V9.Frame.recover,
  `PR034V9.Frame.applied,
  `PR034V9.Frame.read_all,
  `PR034V9.CF.render,
  `PR034V9.CF.signed,
  `PR034V9.signed,
  `PR034V9.Period.failed,
  `PR034V9.sample_mul,
  `PR034V9.period_of_power,
  `PR034V9.onLists_iff,
  `PR034V9.signed_lists,
  `PR034V9.signed_negative,
  `PR034V9.signed_nonzero,
  `PR034V9.runs_root,
  `PR034V9.runs_power,
  `PR034V9.runs_injective,
  `PR034V9.prime_factor,
  `PR034V9.repetition_shift,
  `PR034V9.shift_power,
  `PR034V9.primitive_iff,
  `PR034V9.count_test,
  `PR034V9.fixed_count,
  `PR034V9.fixed_explicit,
  `PR034V9.Grammar.listed,
  `PR034V9.Grammar.generate,
  `PR034V9.Grammar.parse_path,
  `PR034V9.Grammar.leftmost_iff,
  `PR034V9.CFL.present,
  `PR034V9.unary_injective,
  `PR034V9.unary_test,
  `PR034V9.signed_grammar,
  `PR034V9.fixed_grammar,
  `PR034V9.Consumer.split_blocks,
  `PR034V9.Consumer.blocked,
  `PR034V9.Consumer.exact_fixed,
  `PR034V9.Consumer.exact_signed,
  `PR034V9.Consumer.one_marker,
  `PR034V9.Consumer.markers_only,
  `PR034V9.Consumer.composite_accept,
  `PR034V9.Consumer.square_reject,
  `PR034V9.Consumer.mixed_signs,
  `PR034V9.Consumer.strict_zero,
  `PR034V9.Consumer.proper_subset]

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

def closure (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    let some ci := env.find? name | throw (IO.userError s!"Missing {name}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unchecked {name}")
    if ci.isAxiom then
      if !permitted.contains name then throw (IO.userError s!"Unexpected axiom {name}")
      IO.println s!"Found permitted axiom {name}"
    seen := seen.insert name ci
    for dep in ci.getUsedConstantsAsSet do
      todo := dep :: todo
    if let .inductInfo val := ci then
      todo := val.all ++ todo
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Audit}] {}
  let mut roots := targets
  let mut count := 0
  let mut modules := 0
  for mod in src.header.moduleNames, data in src.header.moduleData do
    if mod != `Audit && !(`PR034V9).isPrefixOf mod then continue
    modules := modules + 1
    for ci in data.constants do
      if ci.isAxiom then throw (IO.userError s!"Project axiom {ci.name}")
      if let .thmInfo _ := ci then
        roots := ci.name :: roots
        count := count + 1
  IO.println s!"Found {count} theorem declarations across {modules} project modules."
  let cs ← closure src roots
  let init ← importModules #[{module := `Init}] {}
  for n in permitted do
    let some standard := init.find? n | throw (IO.userError s!"Missing standard axiom {n}")
    let some used := cs[n]? | throw (IO.userError s!"Expected dependency absent {n}")
    unless standard.type == used.type && standard.levelParams == used.levelParams do
      throw (IO.userError s!"Unexpected type for {n}")
  IO.println s!"Rechecking {cs.size} declarations including dependencies."
  let clean ← mkEmptyEnvironment 0
  -- The kernel generates all four quotient primitives in a single declaration.
  -- Submitting their individual entries would register the quotient package four times.
  let queue := cs.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
  -- Lean 4.24 strips the private module prefix for one lookup index.
  -- Replaying all modules in one batch collides on PSigma.casesOn._arg_pusher
  -- in Init.Data.Nat.Gcd and Init.Grind.Ring.CommSolver. Preserve module
  -- boundaries. Carry the entire checked kernel environment to the next batch.
  let mut batches : Array (Std.HashMap Name ConstantInfo) :=
    Array.replicate src.header.moduleNames.size {}
  for (n, ci) in queue do
    let some idx := src.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    batches := batches.modify idx fun group => group.insert n ci
  let mut result := clean.toKernelEnv
  let mut total := 0
  let mut groups := 0
  for batch in batches do
    if batch.isEmpty then continue
    let next ← (Environment.ofKernelEnv result).replay batch
    result := next.toKernelEnv
    groups := groups + 1
    total := total + batch.size
  unless total == queue.size do throw (IO.userError "Incomplete replay queue")
  IO.println s!"Replayed {total} entries in {groups} checked module batches."
  for (n, original) in cs do
    let some checked := result.find? n | throw (IO.userError s!"Not replayed {n}")
    unless checked.type == original.type do throw (IO.userError s!"Type mismatch for {n}")
  for n in targets do
    IO.println s!"Kernel replay passed for {n}."
