import SparseReturns

/-! Main theorem and intermediate lemmas of Preprint 268. -/

open Real MeasureTheory TwoStrips FibreEntropy SparseReturns

example {T R : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hT : 100 ≤ T) (hR : 0 < R) :
    μ.real {x | ∃ (d f : ℕ) (a : ℤ), admissible T R d f a ∧
      |x - (a:ℝ)/d| ≤ exp (-5*exp T)} * T^2 ≤
      1536*R*gridEntropy μ (2^⌈T⌉₊) :=
  adaptive_approximation h₂ h₃ hT hR

example {T η : ℝ} {L b : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hT : 100 ≤ T) (he : 0 < η) (hb : 16 ≤ b*η)
    (hfit : 8*T < η*side T) (hL : 0 < L) :
    μ.real (fastOrbitApproximation T η L b) ≤
      gridEntropy μ L / (T - log 8) + 64 * gridEntropy μ (2^b) / (b*η) :=
  two_resolution h₂ h₃ hT he hb hfit hL

example {k L : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hsec : SectionEstimates) (hi : 0 < μ.real irr)
    (hk : ∀ j, 0 < k j) (hcop : ∀ j, (k j).Coprime 6)
    (hL : ∀ j, 4*k j ≤ L j)
    (ht : Filter.Tendsto (fun j => -log (1 - ‖ReturnEntropy.coefficient (circleLaw μ) (k j)‖))
      Filter.atTop Filter.atTop)
    (S : Finset ℕ) (hs : ∀ j, (k j).primeFactors ⊆ S) :
    Filter.Tendsto (fun j => gridEntropy μ (L j)/
      (-log (1 - ‖ReturnEntropy.coefficient (circleLaw μ) (k j)‖)))
      Filter.atTop Filter.atTop :=
  finite_support_fourier h₂ h₃ hsec hi hk hcop hL ht S hs

#print axioms SparseReturns.packed_information
#print axioms SparseReturns.rich_event
#print axioms SparseReturns.decode_diff
#print axioms SparseReturns.pack_translates
#print axioms SparseReturns.sparse_return_test
#print axioms SparseReturns.StepData.period
#print axioms SparseReturns.StepData.reduce
#print axioms SparseReturns.Exact.projection
#print axioms SparseReturns.rep_injective
#print axioms SparseReturns.passes_of_approximation
#print axioms SparseReturns.Conductor.accessible
#print axioms SparseReturns.adaptive_return
#print axioms SparseReturns.adaptive_approximation

#print axioms SparseReturns.orbit_growth
#print axioms SparseReturns.full_approximation
#print axioms SparseReturns.blocks_rich
#print axioms SparseReturns.two_resolution
#print axioms SparseReturns.integer_grid
#print axioms SparseReturns.fixed_support
#print axioms SparseReturns.surviving_mass
#print axioms SparseReturns.short_entropy
#print axioms SparseReturns.entropy_endpoint
#print axioms SparseReturns.invariant_circle
#print axioms SparseReturns.circle_estimates
#print axioms SparseReturns.fourier_rays
#print axioms SparseReturns.fourier_endpoint
#print axioms SparseReturns.finite_support_fourier
