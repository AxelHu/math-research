import AtomicProfiles
import Lean.Util.CollectAxioms

/-! Independent audit for all declarations in the preprint 242 modules
and their preprint 238 dependencies,
including generated declarations. Run after building the entry point. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`AtomicProfiles).isPrefixOf mod || (`SpectralThresholds).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      modules := modules+1
      decls := decls+n
      proofs := proofs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 64 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms AtomicProfiles.envelope_lower
#print axioms AtomicProfiles.finite_lower
#print axioms AtomicProfiles.wordLaw_energy
#print axioms AtomicProfiles.mixture_all_ranks
#print axioms AtomicProfiles.finite_masses
#print axioms AtomicProfiles.sparse_misses
#print axioms AtomicProfiles.wordPoint_injective
#print axioms AtomicProfiles.wordPoint_periodic
#print axioms AtomicProfiles.zero_support
#print axioms AtomicProfiles.exact_grid_or_gap
#print axioms AtomicProfiles.grid_attains
#print axioms AtomicProfiles.twisted_packet
#print axioms AtomicProfiles.zero_recurrence
#print axioms AtomicProfiles.finite_cover
#print axioms AtomicProfiles.short_count
#print axioms AtomicProfiles.expected_load
#print axioms AtomicProfiles.decoder_bound
#print axioms AtomicProfiles.message_bound
#print axioms AtomicProfiles.shannon_kernel
