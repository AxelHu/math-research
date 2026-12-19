import ProductFibres.Reweight
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Coarse cylinders may overlap. A cylinder that meets the coarse
ball on the source support lies in the enlargement by its diameter.
The same fractional weight works for *all* centres. -/
noncomputable section
namespace ProductFibres.Splice
open MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {Z : Type*} [MetricSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure X}

theorem cylinder_alternative {K : Set X} (hK : ∀ᵐ x ∂μ, x ∈ K)
    {T : X → Z} (ht : Measurable T) {f : X → X} (hf : Measurable f)
    {δ : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, dist (T (f x)) (T (f y)) ≤ δ)
    (a : Z) (r : ℝ) :
    μ.map f (T ⁻¹' closedBall a (δ+r))ᶜ = 0 ∨ μ.map f (T ⁻¹' closedBall a r) = 0 := by
  rw [Measure.map_apply hf (ht measurableSet_closedBall).compl,
    Measure.map_apply hf (ht measurableSet_closedBall)]
  by_cases he : ∃ y ∈ K, T (f y) ∈ closedBall a r
  · obtain ⟨y,hy,hya⟩ := he
    left
    rw [preimage_compl,← mem_ae_iff]
    filter_upwards [hK] with x hx
    exact mem_closedBall.mpr ((dist_triangle _ (T (f y)) _).trans
      (add_le_add (hd x hx y hy) (mem_closedBall.mp hya)))
  · right
    refine measure_mono_null (t:=Kᶜ) ?_ (mem_ae_iff.mp hK)
    exact fun y hy hmem => he ⟨y,hmem,hy⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem pullback {P : X → Y} (hp : Measurable P) {f : X → X} (hf : Measurable f)
    {ρ : ℝ} (hr : 0 < ρ) (Q : X → Y) (b : Y)
    (he : ∀ᵐ x ∂μ, P (f x) = b + ρ • Q x) {r : ℝ} {B : ℝ≥0∞}
    (hc : ∀ a, μ (Q ⁻¹' closedBall a r) ≤ B) (y : Y) :
    μ.map f (P ⁻¹' closedBall y (ρ*r)) ≤ B := by
  rw [Measure.map_apply hf (hp measurableSet_closedBall)]
  refine le_trans (measure_mono_ae ?_) (hc (ρ⁻¹ • (y-b)))
  filter_upwards [he] with x hx h
  have he' : dist (P (f x)) y = ρ * dist (Q x) (ρ⁻¹ • (y-b)) := by
    calc
      _ = dist (b + ρ • Q x) (b + ρ • (ρ⁻¹ • (y-b))) := by
        rw [smul_inv_smul₀ hr.ne',add_sub_cancel,hx]
      _ = _ := by rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos hr]
  exact mem_closedBall.mpr (le_of_mul_le_mul_left
    (he'.symm.le.trans (mem_closedBall.mp h)) hr)

variable {I : Type*} [Fintype I]

/-- The two one-scale restrictions need not be compatible. The retained
fraction is the product of their lower bounds, and the joint bound is
the product of their upper bounds. No extra factor of two is needed. -/
theorem two_scale [IsProbabilityMeasure μ]
    {K : Set X} (hK : ∀ᵐ x ∂μ, x ∈ K) (p : I → ℝ≥0∞)
    (f : I → X → X) (hf : ∀ i, Measurable (f i))
    (hm : μ = ∑ i, p i • μ.map (f i))
    {T : X → Z} (ht : Measurable T) {δ : ℝ}
    (hd : ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist (T (f i x)) (T (f i y)) ≤ δ)
    {P : X → Y} (hp : Measurable P) {ρ : ℝ} (hr : 0 < ρ)
    (Q : I → X → Y) (b : I → Y)
    (he : ∀ i, ∀ᵐ x ∂μ, P (f i x) = b i + ρ • Q i x)
    {s r : ℝ} {A B u v : ℝ≥0∞}
    (coarse : ∃ α : Measure X, α ≤ μ ∧ u ≤ α univ ∧
      ∀ a, α (T ⁻¹' closedBall a (δ+s)) ≤ A)
    (fine : ∀ i, ∃ β : Measure X, β ≤ μ ∧ v ≤ β univ ∧
      ∀ y, β (Q i ⁻¹' closedBall y r) ≤ B) :
    ∃ ξ : Measure X, ξ ≤ μ ∧ u*v ≤ ξ univ ∧
      ∀ a y, ξ ((T ⁻¹' closedBall a s) ∩ (P ⁻¹' closedBall y (ρ*r))) ≤ A*B := by
  obtain ⟨α,ha,hu,hA⟩ := coarse
  choose β hb hv hB using fine
  haveI : ∀ i, IsProbabilityMeasure (μ.map (f i)) :=
    fun i => Measure.isProbabilityMeasure_map (hf i).aemeasurable
  have hq (i : I) : v ≤ (β i).map (f i) univ := by
    rw [Measure.map_apply (hf i) MeasurableSet.univ,preimage_univ]
    exact hv i
  obtain ⟨ξ,hξ,hmass,hcap⟩ := reweight p (fun i => μ.map (f i)) hm ha
    (fun i => (β i).map (f i)) (fun i => Measure.map_mono (hb i) (hf i)) hq
  refine ⟨ξ,hξ,(mul_le_mul_left hu _).trans hmass,?_⟩
  intro a y
  refine le_trans (hcap _ _ B ?_ ?_) (mul_le_mul_left (hA a) _)
  · intro i
    exact (measure_mono inter_subset_right).trans
      (pullback hp (hf i) hr (Q i) (b i) ((he i).filter_mono (ae_mono (hb i))) (hB i) y)
  · intro i
    rcases cylinder_alternative hK ht (hf i) (hd i) a s with h|h
    · exact Or.inl h
    · exact Or.inr ((Measure.absolutelyContinuous_of_le
        (Measure.map_mono (hb i) (hf i))) (measure_mono_null inter_subset_left h))

end ProductFibres.Splice
