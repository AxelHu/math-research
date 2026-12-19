import MovingExceptions.BallStrips

/-! Exceptional cylinder weight directly from closed balls for the
actual transverse observations. The parameter measure is allowed to
depend on the scale and on the cell. -/
noncomputable section
namespace MovingExceptions.Strips

open Metric Function MeasureTheory Module
variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k : ℕ}

def transverse (P : E → X →L[ℝ] Target k) (a₀ : E) (C : X ≃L[ℝ] X)
    (T : X →L[ℝ] W) (θ : Target k) (M : ℝ) (a : E) : W :=
  T ((perturbation P a₀ C M a).adjoint θ)

variable [MeasurableSpace E] [MeasurableSpace W] [OpensMeasurableSpace W]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ W] in
theorem cell_mass (μ : Measure E) {A : Set E} (ha : ∀ᵐ x ∂μ, x ∈ A)
    {f : E → W} (hf : Measurable f) (c : W) (r : ℝ) :
    (μ.map f).real (closedBall c r) = μ.real (A ∩ f ⁻¹' closedBall c r) := by
  rw [Measure.real,Measure.map_apply hf measurableSet_closedBall]
  apply measureReal_congr
  filter_upwards [ha] with x hx
  exact propext ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩

variable [FiniteDimensional ℝ E]

theorem ball_weight (I Z : Type*) [Fintype I] [Fintype Z] (k d : ℕ) (hd : 0 < d)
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
      (u : Submodule ℝ E → I → E) (θ : ι → Target k) (c : ι → W),
    μ.real Set.univ ≤ 1 → ξ.real Set.univ ≤ 1 →
    (∀ i, MeasurableSet (C i)) → Pairwise (Disjoint on C) → (∀ i, C i ⊆ U) →
    0 < M → MeasurableSet cell → (∀ᵐ a ∂μ, a ∈ cell) →
    (∀ a ∈ cell, ‖a - a₀‖ ≤ B₀*M⁻¹) → Flat μ d (M^2)⁻¹ (M^(-η)) →
    (∀ i, ‖(F i).symm.toContinuousLinearMap‖ ≤ K) →
    (∀ i x, ‖T i x‖ = ‖(base (P i) a₀ (F i)).ker.orthogonalProjection x‖) →
    (∀ i, h ≤ ‖θ i‖ ∧ ‖θ i‖ ≤ H) →
    (∀ i, Measurable (transverse (P i) a₀ (F i) (T i) (θ i) M)) →
    (∀ i, M^(-α) ≤ (μ.map (transverse (P i) a₀ (F i) (T i) (θ i) M)).real
        (closedBall (c i) M⁻¹)) →
    (∀ i, ∀ a ∈ cell, ‖P i a - P i a₀ - Q i (a-a₀)‖ ≤ L*‖a-a₀‖^2) →
    (∀ x ∈ U, ∀ z, ‖V x z‖ ≤ B) →
    (∀ i, ∀ x ∈ C i, ∀ z, ∃ v, P i a₀ v = 0 ∧ ‖v‖ ≤ 1 ∧ ‖V x z - (Q i).flip v‖ ≤ D*M⁻¹) →
    (∀ J i, u J i ∈ J ∧ ‖u J i‖ ≤ 1) →
    (∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      Sublevel ξ U (fun x => minors (columns (fun z => coords (V x z)) (u J))) A τ) →
    ∑ i, ξ.real (C i) ≤ M^(α-η*β/d)*C₀ := by
  let R := H*(D*B₀+L*B₀^2)+K
  obtain ⟨C₀,h₀,hbound⟩ :=
    moving_weight (E:=E) I Z k d hd A B H (h/(k+1:ℝ)) R τ β hA (by positivity) hβ hβ' htau
  refine ⟨C₀,h₀,?_⟩
  intro Ω ι _ _ ξ _ μ _ U C M α η cell a₀ P F T _ Q V u θ c hμ hξ hc hpair hU hM hcell
    hsupp hsize hflat hF hT hθ hm hball htay hv hnear hu hsub
  let S (i : ι) := cell ∩ transverse (P i) a₀ (F i) (T i) (θ i) M ⁻¹' closedBall (c i) M⁻¹
  have hS (i) : MeasurableSet (S i) := hcell.inter (measurableSet_closedBall.preimage (hm i))
  have hth (i) : M^(-α) ≤ μ.real (S i) :=
    (hball i).trans_eq (cell_mass μ hsupp (hm i) (c i) M⁻¹)
  refine hbound ξ μ U C S M α η (fun x z => coords (V x z)) u (fun i => (θ i).ofLp)
    hμ hξ hc hpair hU hS hM hth hflat
    (fun x hx z a => (coords_norm _ a).trans (hv x hx z))
    (fun i a => (small_coord _ a).trans (hθ i).2)
    (fun i => large_coord _ hl (hθ i).1) hu hsub ?_
  intro i x hx z
  obtain ⟨v,hk,hn,hq⟩ := hnear i x hx z
  exact continuation_strip (hT i) hM (hF i) hD hL (θ i) (hθ i).2 (c i) v hk hn (Q i) hq
    (fun a ha => hsize a ha.1) (fun a ha => htay i a ha.1) (fun _ ha => ha.2)

end MovingExceptions.Strips
