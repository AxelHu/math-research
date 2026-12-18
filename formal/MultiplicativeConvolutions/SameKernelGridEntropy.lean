import MultiplicativeConvolutions.ObservationKernelAmbiguity

/-! Entropy comparison for every actual law and every common grid
scale when two finite-dimensional linear observations have the same
kernel. Both grid types may have different dimensions and shifts. -/
noncomputable section
namespace MultiplicativeConvolutions.SameKernelGridEntropy

open Filter Set MeasureTheory Topology
open MultiplicativeConvolutions.ObservationKernelAmbiguity
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity
open MultiplicativeConvolutions.ActualGridEntropyComparison
open scoped Classical ENNReal BigOperators

variable {X Z I J : Type*} [MeasurableSpace X] [AddCommGroup Z] [Module ℝ Z]
  [Fintype I] [Fintype J]

theorem linear_fibers_bounded_entropy (A : Z→ₗ[ℝ] (I→ℝ)) (B : Z→ₗ[ℝ] (J→ℝ))
    (hker : LinearMap.ker A=LinearMap.ker B) :
    ∃ L : ℝ,0≤L ∧ ∀ (Q : Measure X) [IsProbabilityMeasure Q] (U : X→Z)
      (_hA : Measurable fun x=>A (U x)) (_hB : Measurable fun x=>B (U x))
      (r : ℝ) (u : I→ℝ) (v : J→ℝ) (K N : ℕ)
      (_hK : ∀ᵐ x ∂Q,∀ i,-(K:ℝ)≤r*A (U x) i+u i ∧ r*A (U x) i+u i≤(K:ℝ))
      (_hN : ∀ᵐ x ∂Q,∀ j,-(N:ℝ)≤r*B (U x) j+v j ∧ r*B (U x) j+v j≤(N:ℝ)),
      |obsEntropy Q (fun x=>floorWord K (fun i=>r*A (U x) i+u i))-
        obsEntropy Q (fun x=>floorWord N (fun j=>r*B (U x) j+v j))|≤L := by
  obtain ⟨D,hD⟩ := factor_controls_scaled_fibers A B (ge_of_eq hker)
  obtain ⟨E,hE⟩ := factor_controls_scaled_fibers B A (le_of_eq hker)
  let C₁ : ℕ := (2*(D+1)+1)^(Fintype.card I)
  let C₂ : ℕ := (2*(E+1)+1)^(Fintype.card J)
  refine ⟨max (Real.log C₁) (Real.log C₂),(Real.log_natCast_nonneg C₁).trans (le_max_left _ _),?_⟩
  intro Q hQ U hA hB r u v K N hK hN
  let F := fun x=>A (U x)
  let G := fun x=>B (U x)
  let f := fun x=>floorWord K (fun i=>r*F x i+u i)
  let g := fun x=>floorWord N (fun j=>r*G x j+v j)
  have hf : Measurable f := (measurable_floorWord K).comp <| measurable_pi_lambda _ fun i=>
    (measurable_const.mul ((measurable_pi_apply i).comp hA)).add measurable_const
  have hg : Measurable g := (measurable_floorWord N).comp <| measurable_pi_lambda _ fun j=>
    (measurable_const.mul ((measurable_pi_apply j).comp hB)).add measurable_const
  obtain ⟨T,hTcard,hTmem⟩ := observation_lists_from_fibers F G D r u v
    (fun x y=>hD r v (U x) (U y))
  obtain ⟨S,hScard,hSmem⟩ := observation_lists_from_fibers G F E r v u
    (fun x y=>hE r u (U x) (U y))
  let T' (a : GridWord J N) := pullList K (T (integerWord a))
  let S' (a : GridWord I K) := pullList N (S (integerWord a))
  have hT : ∀ᵐ x ∂Q,f x∈T' (g x) := by
    filter_upwards [hK,hN] with x hk hn
    apply pullList_mem.mpr
    rw [grid_to_integers K r u (F x) hk,grid_to_integers N r v (G x) hn]
    exact hTmem x
  have hS : ∀ᵐ x ∂Q,g x∈S' (f x) := by
    filter_upwards [hK,hN] with x hk hn
    apply pullList_mem.mpr
    rw [grid_to_integers K r u (F x) hk,grid_to_integers N r v (G x) hn]
    exact hSmem x
  have h := actual_entropy_two_lists Q f g hf hg S' T' hS hT
    (fun a=>(pullList_card _ _).trans (hScard (integerWord a)))
    (fun b=>(pullList_card _ _).trans (hTcard (integerWord b)))
  apply abs_le.mpr
  exact ⟨by linarith only [h.1,le_max_right (Real.log C₁) (Real.log C₂)],
      by linarith only [h.2,le_max_left (Real.log C₁) (Real.log C₂)]⟩

omit [Fintype I] [Fintype J] in
theorem rates_equal_of_bounded_error (f g : ℝ→ℝ) (D₁ D₂ C : ℝ)
    (hf : Tendsto (fun t=>f t/t) atTop (𝓝 D₁))
    (hg : Tendsto (fun t=>g t/t) atTop (𝓝 D₂))
    (hC : ∀ᶠ t in atTop,|f t-g t|≤C) : D₁=D₂ := by
  have hu : Tendsto (fun t : ℝ=>C/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun t : ℝ=>-C/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H : Tendsto (fun t=>f t/t-g t/t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [eventually_gt_atTop (0:ℝ),hC] with t ht h
      rw [←sub_div]
      exact div_le_div_of_nonneg_right (abs_le.mp h).1 ht.le
    · filter_upwards [eventually_gt_atTop (0:ℝ),hC] with t ht h
      rw [←sub_div]
      exact div_le_div_of_nonneg_right (abs_le.mp h).2 ht.le
  exact sub_eq_zero.mp (tendsto_nhds_unique (hf.sub hg) H)

end MultiplicativeConvolutions.SameKernelGridEntropy
