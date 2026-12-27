import Sharp
import Unbounded
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the quotient search, its common-state extension, the endpoint example, the second score, shared boundaries and cofinal limits. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut allCount := 0
  let mut allProofs := 0
  for mod in #[`Quotients, `Retained, `Sharp, `Census, `Seams, `Unbounded] do
    let some index := env.getModuleIdx? mod | throwError "missing module {mod}"
    let data := env.header.moduleData[index.toNat]!
    let mut proofs := 0
    for name in data.constNames do
      let some ci := env.checked.get.find? name | throwError "missing declaration {name}"
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      if ci.isPartial then
        let .str parent "_unsafe_rec" := name | throwError "partial declaration {name}"
        let some (.defnInfo body) := env.checked.get.find? parent |
          throwError "missing total parent of {name}"
        unless body.safety == .safe do throwError "non-total {parent}"
      else
        for dep in ci.getUsedConstantsAsSet do
          if let .str _ "_unsafe_rec" := dep then
            throwError "{name} uses compiler auxiliary {dep}"
      match ci with
      | .axiomInfo _ => throwError "extra axiom {name}"
      | .thmInfo _ => proofs := proofs + 1
      | _ => pure ()
      let (_, st) := ((CollectAxioms.collect name).run env).run audit
      audit := st
    unless proofs > 0 do throwError "no theorems in {mod}"
    modules := modules + 1
    allProofs := allProofs + proofs
    allCount := allCount + data.constNames.size
    logInfo m!"CHECKED {mod} {data.constNames.size} declarations / {proofs} proof constants"
  for a in audit.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains a do
      throwError "unexpected axiom {a}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {allCount} declarations / {allProofs} proof constants {audit.axioms}"

#check CutOverlaps.History.Junction.Witness.erase_cost
#print axioms CutOverlaps.History.Junction.Witness.erase_cost
#check CutOverlaps.History.Junction.Witness.transfer
#print axioms CutOverlaps.History.Junction.Witness.transfer
#check CutOverlaps.History.Junction.Witness.price
#print axioms CutOverlaps.History.Junction.Witness.price
#check CutOverlaps.History.Junction.Witness.uniform
#print axioms CutOverlaps.History.Junction.Witness.uniform
#check CutOverlaps.History.Junction.Witness.extract
#print axioms CutOverlaps.History.Junction.Witness.extract
#check CutOverlaps.History.Junction.Witness.height_strict
#print axioms CutOverlaps.History.Junction.Witness.height_strict
#check CutOverlaps.History.Junction.Witness.occurs_ae
#print axioms CutOverlaps.History.Junction.Witness.occurs_ae
#check CutOverlaps.History.Junction.Witness.matching
#print axioms CutOverlaps.History.Junction.Witness.matching
#check CutOverlaps.History.Junction.Witness.sparse_lower
#print axioms CutOverlaps.History.Junction.Witness.sparse_lower
#check CutOverlaps.History.Junction.Witness.robust
#print axioms CutOverlaps.History.Junction.Witness.robust
#check CutOverlaps.History.Junction.Witness.countable
#print axioms CutOverlaps.History.Junction.Witness.countable
#check CutOverlaps.History.Junction.Witness.cost_upper
#print axioms CutOverlaps.History.Junction.Witness.cost_upper
#check CutOverlaps.History.Junction.Witness.free_bound
#print axioms CutOverlaps.History.Junction.Witness.free_bound
#check CutOverlaps.History.Junction.Witness.by_spelling
#print axioms CutOverlaps.History.Junction.Witness.by_spelling
#check CutOverlaps.History.Junction.Witness.block_cost
#print axioms CutOverlaps.History.Junction.Witness.block_cost
#check CutOverlaps.History.Junction.Witness.blocks
#print axioms CutOverlaps.History.Junction.Witness.blocks
#check CutOverlaps.History.Junction.Witness.upper_free
#print axioms CutOverlaps.History.Junction.Witness.upper_free
#check CutOverlaps.History.Junction.Witness.uniform_lower
#print axioms CutOverlaps.History.Junction.Witness.uniform_lower
#check CutOverlaps.History.Junction.Witness.diagonal
#print axioms CutOverlaps.History.Junction.Witness.diagonal
#check CutOverlaps.History.Junction.Witness.submod_cost
#print axioms CutOverlaps.History.Junction.Witness.submod_cost
#check CutOverlaps.History.Junction.Witness.tends
#print axioms CutOverlaps.History.Junction.Witness.tends
#check CutOverlaps.History.Junction.Witness.submod_value
#print axioms CutOverlaps.History.Junction.Witness.submod_value
#check CutOverlaps.History.Junction.Witness.ends_gap
#print axioms CutOverlaps.History.Junction.Witness.ends_gap
#check CutOverlaps.History.Junction.Witness.trapping
#print axioms CutOverlaps.History.Junction.Witness.trapping
#check CutOverlaps.History.Junction.Witness.finite
#print axioms CutOverlaps.History.Junction.Witness.finite
#check CutOverlaps.History.Junction.Witness.compress
#print axioms CutOverlaps.History.Junction.Witness.compress
#check CutOverlaps.History.Junction.Witness.scan
#print axioms CutOverlaps.History.Junction.Witness.scan
#check CutOverlaps.History.Junction.Witness.locked
#print axioms CutOverlaps.History.Junction.Witness.locked
#check CutOverlaps.History.Junction.Witness.double_bound
#print axioms CutOverlaps.History.Junction.Witness.double_bound
#check CutOverlaps.History.Junction.Witness.avoid
#print axioms CutOverlaps.History.Junction.Witness.avoid
#check CutOverlaps.History.Junction.Witness.upper
#print axioms CutOverlaps.History.Junction.Witness.upper
#check CutOverlaps.History.Junction.Witness.later
#print axioms CutOverlaps.History.Junction.Witness.later
#check CutOverlaps.History.Junction.Witness.second_one
#print axioms CutOverlaps.History.Junction.Witness.second_one
#check CutOverlaps.History.Junction.Witness.certificate
#print axioms CutOverlaps.History.Junction.Witness.certificate
#check CutOverlaps.History.Junction.Witness.real_family
#print axioms CutOverlaps.History.Junction.Witness.real_family
#check CutOverlaps.History.Junction.Witness.original
#print axioms CutOverlaps.History.Junction.Witness.original

#check CutOverlaps.History.Junction.Witness.Sharp.act
#print axioms CutOverlaps.History.Junction.Witness.Sharp.act
#check CutOverlaps.History.Junction.Witness.Sharp.word_mass
#print axioms CutOverlaps.History.Junction.Witness.Sharp.word_mass
#check CutOverlaps.History.Junction.Witness.Sharp.one_state
#print axioms CutOverlaps.History.Junction.Witness.Sharp.one_state
#check CutOverlaps.History.Junction.Witness.Sharp.active_singleton
#print axioms CutOverlaps.History.Junction.Witness.Sharp.active_singleton
#check CutOverlaps.History.Junction.Witness.Sharp.room
#print axioms CutOverlaps.History.Junction.Witness.Sharp.room
#check CutOverlaps.History.Junction.Witness.Sharp.at_state
#print axioms CutOverlaps.History.Junction.Witness.Sharp.at_state
#check CutOverlaps.History.Junction.Witness.Sharp.unique_translation
#print axioms CutOverlaps.History.Junction.Witness.Sharp.unique_translation
#check CutOverlaps.History.Junction.Witness.Sharp.irrational_translation
#print axioms CutOverlaps.History.Junction.Witness.Sharp.irrational_translation
#check CutOverlaps.History.Junction.Witness.Sharp.separates_line
#print axioms CutOverlaps.History.Junction.Witness.Sharp.separates_line
#check CutOverlaps.History.Junction.Witness.Sharp.diagonal
#print axioms CutOverlaps.History.Junction.Witness.Sharp.diagonal
#check CutOverlaps.History.Junction.Witness.Sharp.not_forced
#print axioms CutOverlaps.History.Junction.Witness.Sharp.not_forced
#check CutOverlaps.History.Junction.Witness.Sharp.free_bits
#print axioms CutOverlaps.History.Junction.Witness.Sharp.free_bits
#check CutOverlaps.History.Junction.Witness.Sharp.rate
#print axioms CutOverlaps.History.Junction.Witness.Sharp.rate
#check CutOverlaps.History.Junction.Witness.Sharp.endpoint
#print axioms CutOverlaps.History.Junction.Witness.Sharp.endpoint
#check CutOverlaps.History.Junction.Witness.Sharp.least
#print axioms CutOverlaps.History.Junction.Witness.Sharp.least
#check CutOverlaps.History.Junction.Witness.Sharp.sharp
#print axioms CutOverlaps.History.Junction.Witness.Sharp.sharp
#check CutOverlaps.History.Junction.Witness.Sharp.endpoint_uncountable
#print axioms CutOverlaps.History.Junction.Witness.Sharp.endpoint_uncountable

#check CutOverlaps.History.Junction.Witness.Census.test_count
#print axioms CutOverlaps.History.Junction.Witness.Census.test_count
#check CutOverlaps.History.Junction.Witness.Census.choices_bound
#print axioms CutOverlaps.History.Junction.Witness.Census.choices_bound
#check CutOverlaps.History.Junction.Witness.Census.double_list_bound
#print axioms CutOverlaps.History.Junction.Witness.Census.double_list_bound
#check CutOverlaps.History.Junction.Witness.Census.first_scan
#print axioms CutOverlaps.History.Junction.Witness.Census.first_scan
#check CutOverlaps.History.Junction.Witness.Census.winner_mem
#print axioms CutOverlaps.History.Junction.Witness.Census.winner_mem
#check CutOverlaps.History.Junction.Witness.Census.double_selected
#print axioms CutOverlaps.History.Junction.Witness.Census.double_selected
#check CutOverlaps.History.Junction.Witness.Census.exclude_scan
#print axioms CutOverlaps.History.Junction.Witness.Census.exclude_scan
#check CutOverlaps.History.Junction.Witness.Census.second_after_exclusion
#print axioms CutOverlaps.History.Junction.Witness.Census.second_after_exclusion
#check CutOverlaps.History.Junction.Witness.Census.remaining_minimum
#print axioms CutOverlaps.History.Junction.Witness.Census.remaining_minimum
#check CutOverlaps.History.Junction.Witness.Census.second_scan
#print axioms CutOverlaps.History.Junction.Witness.Census.second_scan
#check CutOverlaps.History.Junction.Witness.Census.first_le_second
#print axioms CutOverlaps.History.Junction.Witness.Census.first_le_second
#check CutOverlaps.History.Junction.Witness.Census.barrier_member
#print axioms CutOverlaps.History.Junction.Witness.Census.barrier_member
#check CutOverlaps.History.Junction.Witness.Census.barrier_lower_iff
#print axioms CutOverlaps.History.Junction.Witness.Census.barrier_lower_iff
#check CutOverlaps.History.Junction.Witness.Census.one_le_barrier
#print axioms CutOverlaps.History.Junction.Witness.Census.one_le_barrier
#check CutOverlaps.History.Junction.Witness.Census.barrier_lower
#print axioms CutOverlaps.History.Junction.Witness.Census.barrier_lower
#check CutOverlaps.History.Junction.Witness.Census.first_upper
#print axioms CutOverlaps.History.Junction.Witness.Census.first_upper
#check CutOverlaps.History.Junction.Witness.Census.second_upper
#print axioms CutOverlaps.History.Junction.Witness.Census.second_upper
#check CutOverlaps.History.Junction.Witness.Census.error_tends
#print axioms CutOverlaps.History.Junction.Witness.Census.error_tends
#check CutOverlaps.History.Junction.Witness.Census.first_limit
#print axioms CutOverlaps.History.Junction.Witness.Census.first_limit
#check CutOverlaps.History.Junction.Witness.Census.second_limit
#print axioms CutOverlaps.History.Junction.Witness.Census.second_limit
#check CutOverlaps.History.Junction.Witness.Census.difference_limit
#print axioms CutOverlaps.History.Junction.Witness.Census.difference_limit
#check CutOverlaps.History.Junction.Witness.Census.gap_iff
#print axioms CutOverlaps.History.Junction.Witness.Census.gap_iff
#check CutOverlaps.History.Junction.Witness.Census.diagonal_gap_iff
#print axioms CutOverlaps.History.Junction.Witness.Census.diagonal_gap_iff
#check CutOverlaps.History.Junction.Witness.Census.uniform_gap_iff
#print axioms CutOverlaps.History.Junction.Witness.Census.uniform_gap_iff
#check CutOverlaps.History.Junction.Witness.Census.relative_gap
#print axioms CutOverlaps.History.Junction.Witness.Census.relative_gap
#check CutOverlaps.History.Junction.Witness.Seams.masked_bound
#print axioms CutOverlaps.History.Junction.Witness.Seams.masked_bound
#check CutOverlaps.History.Junction.Witness.Seams.endpoint_residual
#print axioms CutOverlaps.History.Junction.Witness.Seams.endpoint_residual
#check CutOverlaps.History.Junction.Witness.Seams.spelling_endpoints
#print axioms CutOverlaps.History.Junction.Witness.Seams.spelling_endpoints
#check CutOverlaps.History.Junction.Witness.Seams.cost_mono
#print axioms CutOverlaps.History.Junction.Witness.Seams.cost_mono
#check CutOverlaps.History.Junction.Witness.Seams.append_bound
#print axioms CutOverlaps.History.Junction.Witness.Seams.append_bound
#check CutOverlaps.History.Junction.Witness.Seams.record_bound
#print axioms CutOverlaps.History.Junction.Witness.Seams.record_bound
#check CutOverlaps.History.Junction.Witness.Seams.price_nonneg
#print axioms CutOverlaps.History.Junction.Witness.Seams.price_nonneg
#check CutOverlaps.History.Junction.Witness.Seams.packets
#print axioms CutOverlaps.History.Junction.Witness.Seams.packets
#check CutOverlaps.History.Junction.Witness.Seams.with_tail
#print axioms CutOverlaps.History.Junction.Witness.Seams.with_tail
#check CutOverlaps.History.Junction.Witness.Seams.packet_cost
#print axioms CutOverlaps.History.Junction.Witness.Seams.packet_cost
#check CutOverlaps.History.Junction.Witness.Seams.packet_average
#print axioms CutOverlaps.History.Junction.Witness.Seams.packet_average
#check CutOverlaps.History.Junction.Witness.Seams.packet_rate
#print axioms CutOverlaps.History.Junction.Witness.Seams.packet_rate
#check CutOverlaps.History.Junction.Witness.Seams.transition_le
#print axioms CutOverlaps.History.Junction.Witness.Seams.transition_le
#check CutOverlaps.History.Junction.Witness.Seams.fee_bound
#print axioms CutOverlaps.History.Junction.Witness.Seams.fee_bound
#check CutOverlaps.History.Junction.Witness.Seams.improves
#print axioms CutOverlaps.History.Junction.Witness.Seams.improves
#check CutOverlaps.History.Junction.Witness.Seams.allowance
#print axioms CutOverlaps.History.Junction.Witness.Seams.allowance
#check CutOverlaps.History.Junction.Witness.Seams.explicit_bound
#print axioms CutOverlaps.History.Junction.Witness.Seams.explicit_bound
#check CutOverlaps.History.Junction.Witness.Seams.upper
#print axioms CutOverlaps.History.Junction.Witness.Seams.upper
#check CutOverlaps.History.Junction.Witness.Seams.later
#print axioms CutOverlaps.History.Junction.Witness.Seams.later
#check CutOverlaps.History.Junction.Witness.Seams.certificate
#print axioms CutOverlaps.History.Junction.Witness.Seams.certificate
#check CutOverlaps.History.Junction.Witness.Seams.finite_mono
#print axioms CutOverlaps.History.Junction.Witness.Seams.finite_mono
#check CutOverlaps.History.Junction.Witness.Seams.trim
#print axioms CutOverlaps.History.Junction.Witness.Seams.trim
#check CutOverlaps.History.Junction.Witness.Seams.first_trim
#print axioms CutOverlaps.History.Junction.Witness.Seams.first_trim
#check CutOverlaps.History.Junction.Witness.Seams.second_trim
#print axioms CutOverlaps.History.Junction.Witness.Seams.second_trim
#check CutOverlaps.History.Junction.Witness.Seams.uniform_deficit
#print axioms CutOverlaps.History.Junction.Witness.Seams.uniform_deficit
#check CutOverlaps.History.Junction.Witness.Seams.score_limit
#print axioms CutOverlaps.History.Junction.Witness.Seams.score_limit
#check CutOverlaps.History.Junction.Witness.Seams.two_parameter_first
#print axioms CutOverlaps.History.Junction.Witness.Seams.two_parameter_first
#check CutOverlaps.History.Junction.Witness.Seams.two_parameter_second
#print axioms CutOverlaps.History.Junction.Witness.Seams.two_parameter_second
#check CutOverlaps.History.Junction.Witness.Seams.two_parameter_gap
#print axioms CutOverlaps.History.Junction.Witness.Seams.two_parameter_gap
#check CutOverlaps.History.Junction.Witness.Seams.quadrant_gap_iff
#print axioms CutOverlaps.History.Junction.Witness.Seams.quadrant_gap_iff
#check CutOverlaps.History.Junction.Witness.Seams.quadrant_trapping
#print axioms CutOverlaps.History.Junction.Witness.Seams.quadrant_trapping
#check CutOverlaps.History.Junction.Witness.Seams.quadrant_lock
#print axioms CutOverlaps.History.Junction.Witness.Seams.quadrant_lock
