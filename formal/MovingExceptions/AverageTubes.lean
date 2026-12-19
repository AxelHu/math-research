import MovingExceptions.AverageFailures

/-! A cap tested separately on each cylinder gives a quantitative
average. All bad frequencies and centers can depend on the cylinder.
The cap is on the pushforward by the actual matrix perturbation. -/
noncomputable section
namespace MovingExceptions.Strips
open MeasureTheory Metric Module Function
open scoped ENNReal
variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k : ℕ}

variable [MeasurableSpace E] [MeasurableSpace W] [BorelSpace W]

    [MeasurableSpace (X →L[ℝ] Target k)] [BorelSpace (X →L[ℝ] Target k)]

theorem measurable_observation (T : X →L[ℝ] W) (θ : Target k) :
    Measurable (fun V : X →L[ℝ] Target k => T (V.adjoint θ)) :=
  (T.continuous.comp
    ((ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=X) (F:=Target k)).continuous.clm_apply
      continuous_const)).measurable

variable [FiniteDimensional ℝ E]

theorem with_tubes (I Z : Type*) [Fintype I] [Fintype Z] (d : ℕ) (hd : 0 < d)
    (A B H h B₀ D L K τ β : ℝ) (hA : 0 ≤ A) (hl : 0 < h)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (htau : β < 2*τ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (ξ : Measure Ω) [IsFiniteMeasure ξ]
      (μ : Measure E) [IsFiniteMeasure μ] (U : Set Ω) (C : ι → Set Ω)
      (M α η : ℝ) (cell : Set E) (a₀ : E)
      (P : ι → E → X →L[ℝ] Target k) (F : ι → X ≃L[ℝ] X) (T : ι → X →L[ℝ] W)
      [∀ i, (base (P i) a₀ (F i)).ker.HasOrthogonalProjection]
      (Q : ι → E →L[ℝ] X →L[ℝ] Target k)
      (V : Ω → Z → E →L[ℝ] Target k)
      (u : Submodule ℝ E → I → E) (Dθ : Set (Target k))
      (f : ι → ℝ≥0∞) (G gain : ℝ≥0∞),
    μ.real Set.univ ≤ 1 → ξ.real Set.univ ≤ 1 →
    (∀ i, MeasurableSet (C i)) → Pairwise (Disjoint on C) → (∀ i, C i ⊆ U) →
    0 < M → MeasurableSet cell → (∀ᵐ a ∂μ, a ∈ cell) →
    (∀ a ∈ cell, ‖a - a₀‖ ≤ B₀*M⁻¹) → Flat μ d (M^2)⁻¹ (M^(-η)) →
    (∀ i, ‖(F i).symm.toContinuousLinearMap‖ ≤ K) →
    (∀ i x, ‖T i x‖ = ‖(base (P i) a₀ (F i)).ker.orthogonalProjection x‖) →
    (∀ θ ∈ Dθ, h ≤ ‖θ‖ ∧ ‖θ‖ ≤ H) →
    (∀ i, Measurable (perturbation (P i) a₀ (F i) M)) →
    (∀ i, f i ≤ G) →
    (∀ i, (∀ θ ∈ Dθ, ∀ y,
      (μ.map (perturbation (P i) a₀ (F i) M)).map
        (fun V => T i (V.adjoint θ)) (closedBall y M⁻¹) ≤ ENNReal.ofReal (M^(-α))) →
      f i ≤ gain) →
    (∀ i, ∀ a ∈ cell, ‖P i a - P i a₀ - Q i (a-a₀)‖ ≤ L*‖a-a₀‖^2) →
    (∀ x ∈ U, ∀ z, ‖V x z‖ ≤ B) →
    (∀ i, ∀ x ∈ C i, ∀ z, ∃ v, P i a₀ v = 0 ∧ ‖v‖ ≤ 1 ∧ ‖V x z - (Q i).flip v‖ ≤ D*M⁻¹) →
    (∀ J i, u J i ∈ J ∧ ‖u J i‖ ≤ 1) →
    (∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      Sublevel ξ U (fun x => minors (columns (fun z => coords (V x z)) (u J))) A τ) →
    ∑ i, ξ (C i) * f i ≤ gain + ENNReal.ofReal (M^(α-η*β/d)*C₀) * G := by
  classical
  obtain ⟨C₀,h₀,Hbad⟩ := ball_weight (E:=E) (X:=X) (W:=W)
    I Z k d hd A B H h B₀ D L K τ β hA hl hD hL hβ hβ' htau
  refine ⟨C₀,h₀,?_⟩
  intro Ω ι _ _ ξ _ μ _ U C M α η cell a₀ P F T _ Q V u Dθ f G gain hμ hξ hc hp hU
    hM hcell hsupp hsize hflat hF hT hθ hm hG hgain htay hv hnear hu hsub
  apply average hξ hc hp f G gain _ hG
  let Bad := {i // gain < f i}
  have witness (i : Bad) : ∃ θ ∈ Dθ, ∃ y,
      M^(-α) ≤ (μ.map (transverse (P i) a₀ (F i) (T i) θ M)).real
        (closedBall y M⁻¹) := by
    by_contra! fail
    apply (not_le.mpr i.property)
    apply hgain
    intro θ hmem y
    rw [Measure.map_map (measurable_observation (T i) θ) (hm i)]
    have b := ENNReal.ofReal_le_ofReal (fail θ hmem y).le
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at b
    exact b
  choose θ hmem y hh using witness
  exact Hbad ξ μ U (fun i : Bad => C i) M α η cell a₀ (fun i => P i) (fun i => F i)
    (fun i => T i) (fun i => Q i) V u θ y hμ hξ (fun i => hc i)
    (fun _ _ h => hp (mt Subtype.ext h)) (fun i => hU i) hM hcell hsupp hsize hflat
    (fun i => hF i) (fun i => hT i) (fun i => hθ _ (hmem i))
    (fun i => (measurable_observation (T i) (θ i)).comp (hm i)) hh
    (fun i => htay i) hv (fun i => hnear i) hu hsub

end MovingExceptions.Strips
