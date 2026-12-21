import GaussianPins.FibreCost.Charge

/-! A sharp measurable majorant in the diameter normalization of
Hausdorff measure. Fatou is applied to measurable functions only. -/
noncomputable section
namespace FibreCost
open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → Y} {d k : ℝ} {E : Set X} {ν : Measure Y}

def total (f : X → Y) (d : ℝ) (T : ℕ → Set X) (y : Y) :=
  ∑' i, charge f d (T i) y

omit [MeasurableSpace X] [BorelSpace X] in
lemma total_measurable (f : X → Y) (d : ℝ) (T : ℕ → Set X) :
    Measurable (total f d T) :=
  Measurable.ennreal_tsum fun _ => charge_measurable _ _ _

omit [MeasurableSpace X] [BorelSpace X] in
lemma total_le (hf : LipschitzWith 1 f) (hd : 0<d) (hk : 0≤k)
    (hg : Growth ν k) (T : ℕ → Set X) :
    (∫⁻ y, total f d T y ∂ν)≤∑' i, ediam (T i)^(d+k) := by
  unfold total
  rw [lintegral_tsum (fun i => (charge_measurable f d (T i)).aemeasurable)]
  exact ENNReal.tsum_le_tsum fun _ => charge_integral hf hd hk hg _

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma lower_fibre (f : X → Y) (hd : 0<d) (T : ℕ → ℕ → Set X)
    (hc : ∀ n, E ⊆ ⋃ i, T n i) (hm : ∀ n i, ediam (T n i)≤mesh n) (y : Y) :
    μH[d] (slice f E y) ≤ liminf (fun n => total f d (T n) y) atTop := by
  have h (n : ℕ) : slice f E y ⊆ ⋃ i, slice f (T n i) y := by
    rintro x ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc n hx)
    exact mem_iUnion.mpr ⟨i,hi,hy⟩
  refine (hausdorffMeasure_le_liminf_tsum (ι:=fun _ => ℕ)
    d _ mesh mesh_limit (fun n i => slice f (T n i) y)
    (Eventually.of_forall fun n i => (slice_diam _ _ _).trans (hm n i))
    (Eventually.of_forall h)).trans ?_
  exact liminf_le_liminf (Eventually.of_forall fun _ =>
    ENNReal.tsum_le_tsum fun _ => charge_bound f hd _ y)

theorem majorant (hf : LipschitzWith 1 f) (hd : 0<d) (hk : 0≤k) (hg : Growth ν k)
    (E : Set X) :
    ∃ g : Y → ℝ≥0∞, Measurable g ∧ (∀ y, μH[d] (slice f E y)≤g y) ∧
      (∫⁻ y, g y ∂ν)≤μH[d+k] E := by
  by_cases he : μH[d+k] E=∞
  · exact ⟨fun _ => ∞,measurable_const,fun _ => le_top,by rw [he]; exact le_top⟩
  choose T hc hm hb using almost_cover (add_pos_of_pos_of_nonneg hd hk) he
  let F (n : ℕ) := total f d (T n)
  have hF (n : ℕ) : Measurable (F n) := total_measurable _ _ _
  have hlim : Tendsto (fun n => μH[d+k] E+mesh n) atTop (𝓝 (μH[d+k] E)) := by
    simpa using (mesh_limit.const_add (μH[d+k] E))
  refine ⟨_,Measurable.liminf hF,lower_fibre f hd T hc hm,?_⟩
  refine (lintegral_liminf_le hF).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall fun n =>
    (total_le hf hd hk hg (T n)).trans (hb n))).trans_eq hlim.liminf_eq

end FibreCost
