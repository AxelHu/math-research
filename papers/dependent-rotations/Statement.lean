import DependentRotations

#check DependentRotations.Mass.common_projection
#check DependentRotations.Mass.Dominates.angle
#check DependentRotations.AngleBound.projection_error
#check DependentRotations.Mixing.StationaryWords.dominates
#check DependentRotations.Mixing.StationaryWords.projection_step
#check DependentRotations.Mixing.StationaryWords.power_drop
#check DependentRotations.Mixing.CosetData.stationary_comparison
#check DependentRotations.Chain.fourth_alternating_variation
#check DependentRotations.Mixing.open_component_of_rotation
#check DependentRotations.Mixing.rotation_initial_net
#check DependentRotations.Mixing.faithful_short_nets
#check DependentRotations.Mixing.local_compare_rotations
#check DependentRotations.Mixing.local_rare_rotations
#check DependentRotations.Mixing.closedDerived_spanned
#check DependentRotations.Mixing.closedDerived_local
#check DependentRotations.Mixing.compact_matrix_nets
#check DependentRotations.Mixing.matrix_compare_rotations
#check DependentRotations.Mixing.matrix_rare_rotations

/-! A reader can start with normalized cylinder masses and the two
marginal identities. The sampling law is existential and is fixed
before the test function. -/
noncomputable section

namespace DependentRotations.Reader

open MeasureTheory Filter DependentRotations.Mixing

attribute [local instance] closedDerived_normal closedDerived_compact
  compactHaar_probability compactHaar_invariant

variable {K E α : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [T2Space K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [DecidableEq α]

local notation "H" => closedDerived K

theorem comparison (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (v : α → K)
    (hc : ∀ y, Continuous fun g : K => ρ g y) (hf : Function.Injective ρ)
    (hv : Dense (Subgroup.closure (Set.range v) : Set K))
    (p : List α → ℝ) (C : ℝ) (hp : p [] = 1) (hpos : ∀ w, 0 < p w)
    (hr : ∀ w, ∑ a : α, p (w ++ [a]) = p w)
    (hl : ∀ w, ∑ a : α, p (a :: w) = p w)
    (hlo : ∀ u v, p u * p v ≤ C * p (u ++ v))
    (hhi : ∀ u v, p (u ++ v) ≤ C * (p u * p v))
    (A P : ℝ) (ha : 0 < A) (hb : 0 < P) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ m : ℕ in atTop, ∃ ν : (Fin m → α) → ℝ,
      (∀ w, 0 ≤ ν w) ∧ (∑ w, ν w) = 1 ∧
      (∀ w, D⁻¹ * p (List.ofFn w) ≤ ν w ∧ ν w ≤ D * p (List.ofFn w)) ∧
      ∀ F : (α → ℤ) → K → ℝ, (∀ z x, ‖F z x‖ ≤ 1) →
        (∀ z (x : K) (g h : H),
          ‖F z (x*g.val) - F z (x*h.val)‖ ≤ rotationDist ρ g h * (m : ℝ)^P) →
        |∑ w, ν w *
          (F (counts (List.ofFn w)) (wordValue v (List.ofFn w))⁻¹ -
            ∫ g : H, F (counts (List.ofFn w)) ((wordValue v (List.ofFn w))⁻¹ * g.val)
              ∂compactHaar H)| ≤ (m : ℝ)^(-A) := by
  have hs : StationaryWords p := ⟨hpos, hr, hl⟩
  have hc1 : 1 ≤ C := by simpa only [List.nil_append, hp, one_mul, mul_one] using hlo [] []
  have hw : WordSource p C := by
    refine ⟨hc1, fun n => ⟨fun w => (hpos _).le, ?_⟩, hlo, hhi⟩
    simpa only [List.nil_append, hp, marginal] using hs.append_sum n []
  obtain ⟨b, _, he⟩ := matrix_compare_rotations ρ hc hf hv hs hw
  obtain ⟨k, _, h⟩ := he b le_rfl A P ha.le hb.le
  refine ⟨C^(2*k), one_le_pow₀ hc1, ?_⟩
  filter_upwards [h] with m hm
  exact ⟨cutLaw p b k m, hm.1.nonneg, hm.1.total, hm.2.1, hm.2.2⟩

#print axioms comparison

end DependentRotations.Reader

#check DependentRotations.Mixing.Single.derived_width
#check DependentRotations.Mixing.Single.derived_correction
#check DependentRotations.Mixing.Single.matrix_precision
#check DependentRotations.Mixing.Two.exact_pair
#check DependentRotations.Mixing.Two.derived_eq_closure
#check DependentRotations.Mixing.Two.algebraic_properties
#check DependentRotations.Mixing.Two.algebraic_pair
#check DependentRotations.Mixing.Two.algebraic_precision

#check DependentRotations.Mixing.Two.barrier_radius
#check DependentRotations.Mixing.Two.regular_pair
#check DependentRotations.Mixing.Two.uniform_lifts
#check DependentRotations.Mixing.Two.tree_lift
#check DependentRotations.Mixing.Two.uniform_tree
#check DependentRotations.Mixing.Two.algebraic_tree
#check DependentRotations.Mixing.Two.necessary_cost
#check DependentRotations.Mixing.Two.algebraic_path
