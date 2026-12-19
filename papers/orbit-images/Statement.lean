import OrbitImages

/-! Selected theorems only. The entropy dimension theorem is not formalized here. -/

namespace OrbitImagesChecks
open Module MeasureTheory OrbitImages

theorem one_plane {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
    (P : ι → E →ₗ[ℝ] F) (δ : ℕ → ℝ) (p R : ℝ)
    (hδ : 0 ≤ δ 0) (hm : Monotone δ)
    (hstep : ∀ n, (R+2) * δ n ≤ δ (n+1))
    (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ U : Submodule ℝ E,
      let A := {i | Quiet U (δ (finrank ℝ U)) (P i)}
      p^(finrank ℝ E) ≤ μ.real A ∧
      ∀ (J : Type) [Fintype J], Fintype.card J * p < 1 →
      ∀ y : J → E, (∀ j, ‖y j‖ ≤ R) →
      ∃ i ∈ A, ∀ j, ‖P i (y j)‖ ≤ δ 0 → ∃ u ∈ U, ‖y j - u‖ < 1 :=
  joint_focus μ P δ p R hδ hm hstep hp hp'

section
variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    (a : ℕ → V →ₗ[ℝ] E) (U : Submodule ℝ V)

theorem read_row (j : ℕ) :
    ∃ u : (V ⧸ U) →ₗ[ℝ] (E ⧸ pivot a U j),
    ∀ x : V, (∀ i < j, a i x = 0) → u (U.mkQ x) = (pivot a U j).mkQ (a j x) :=
  pivot_recovery a U j

theorem rank_budget [FiniteDimensional ℝ V] (m : ℕ)
    (h : ∀ x : V, (∀ i < m, a i x = 0) → x = 0) :
    ∑ j ∈ Finset.range m, finrank ℝ (pivot a U j) = finrank ℝ U :=
  pivot_sum a U m h

theorem uniform_gap [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (m : ℕ) (h : ∀ x : V, (∀ i < m, a i x = 0) → x = 0)
    (hU : U ≠ ⊥) (row : ℕ → ℝ) (price rate err gap : ℝ)
    (hm : err < gap) (hl : ∑ j ∈ Finset.range m, row j - err ≤ price)
    (hw : ∀ j < m, rate ≤ row j + finrank ℝ (pivot a U j))
    (hs : ∀ j < m, pivot a U j ≠ ⊥ →
      rate + gap ≤ row j + finrank ℝ (pivot a U j)) :
    m * rate < price + finrank ℝ U :=
  strict_lift a U m h hU row price rate err gap hm hl hw hs

end

theorem specialize {X T : Type*} [Finite T]
    (c : ℚ →+* ℝ) (v : X → T → ℝ) (A : Set (MvPolynomial T ℚ)) (score : X → ℝ)
    (h : ∀ x y, (∀ p ∈ A, MvPolynomial.eval₂ c (v x) p = 0 →
      MvPolynomial.eval₂ c (v y) p = 0) → score y ≤ score x) :
    (Set.range score).Countable ∧
    ∀ s : ℝ, ∃ Z : Set (Finset (MvPolynomial T ℚ)), Z.Countable ∧
      (∀ J ∈ Z, (↑J : Set (MvPolynomial T ℚ)) ⊆ A) ∧
      {x | score x ≤ s} = ⋃ J ∈ Z, {x | ∀ p ∈ J, MvPolynomial.eval₂ c (v x) p = 0} :=
  polynomial_conclusions c v A score h

end OrbitImagesChecks

#check OrbitLinear.powers_near_component
#check OrbitLinear.Action.trivial_of_small_powers
#check OrbitLinear.Action.finite_restriction
#check OrbitLinear.Action.finite_iff_fixed
#check OrbitLinear.compact_rotations
#check OrbitLinear.rotate_projection
#check OrbitLinear.finite_simultaneous
#check OrbitLinear.subspace_orbit_iff
#check OrbitLinear.rotations_iff

#print OrbitLinear.Orth
#print OrbitLinear.rotations
#print OrbitLinear.rotate
#print OrbitLinear.stable

#check OrbitFlags.greatest
#check OrbitFlags.envelope
#check OrbitFlags.test_iff_support
#check OrbitFlags.Test.common_bound
#check OrbitFlags.Test.estimate
#check OrbitFlags.test_iff_admissible
#check OrbitFlags.pair_max
#check OrbitFlags.vertex_count
#check OrbitFlags.opt_bracket
#check OrbitFlags.Bracket.criterion
#check OrbitFlags.Bracket.unique
#check OrbitFlags.flag_rank
#check OrbitFlags.one_chain
#check OrbitFlags.rank_gap
#check OrbitFlags.failure

#print OrbitFlags.Admissible
#print OrbitFlags.Band
#print OrbitFlags.Flag
#print OrbitFlags.Test
#print OrbitFlags.Support
#print OrbitFlags.Vertex
#print OrbitFlags.Bracket
#print OrbitFlags.pair

#check OrbitRange.Model.lower_zero
#check OrbitRange.Model.lower_top
#check OrbitRange.Model.lower_increment
#check OrbitRange.Model.bound
#check OrbitRange.Model.universal_iff
#check OrbitRange.Model.worst
#check OrbitRange.Model.loss_gap
#check OrbitRange.Model.path_lipschitz
#check OrbitRange.Model.path_triangle
#check OrbitRange.Model.parameters
#check OrbitRange.column_formula
#check OrbitRange.rotated_quotient
#check OrbitRange.analytic_rank
#check OrbitRange.criterion
#check OrbitRange.analytic_parameters

#print OrbitRange.Model
#print OrbitRange.Model.valid
#print OrbitRange.Model.cost
#print OrbitRange.Model.lower
#print OrbitRange.Model.score
#print OrbitRange.Model.path
#print OrbitRange.Model.quotient
#print OrbitRange.analytic
