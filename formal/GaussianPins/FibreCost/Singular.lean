import GaussianPins.FibreCost.Fatou

/-! On the complement of a singular image the fibres have zero
critical Hausdorff measure almost everywhere, including when the
projected set contains an interval. -/
noncomputable section
namespace FibreCost
open MeasureTheory Measure Metric Set Filter Topology
open scoped ENNReal NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → Y} {d k : ℝ} {E : Set X} {ν : Measure Y} {μ : Measure X}

theorem null_slices (hf : LipschitzWith 1 f) (hd : 0<d) (hk : 0≤k) (hg : Growth ν k)
    (he : μH[d+k] E=0) :
    ∀ᵐ y ∂ν, μH[d] (slice f E y)=0 := by
  obtain ⟨g,hm,hb,hi⟩ := majorant hf hd hk hg E
  have ha := (lintegral_eq_zero_iff hm).mp (nonpos_iff_eq_zero.mp (hi.trans_eq he))
  filter_upwards [ha] with y hy
  exact nonpos_iff_eq_zero.mp ((hb y).trans_eq hy)

theorem singular_slices (hf : LipschitzWith 1 f) (hd : 0<d) (hk : 0≤k)
    (hg : Growth ν k) (hm : (μH[d+k]).restrict E ≪ μ) (hs : μ.map f ⟂ₘ ν) :
    ∀ᵐ y ∂ν, μH[d] (slice f E y)=0 := by
  obtain ⟨S,hS,h₁,h₂⟩ := hs
  have hp := hf.continuous.measurable
  rw [Measure.map_apply hp hS] at h₁
  have he : μH[d+k] (f ⁻¹' S ∩ E)=0 := by
    have h := hm h₁
    rwa [Measure.restrict_apply (hp hS)] at h
  have ha : ∀ᵐ y ∂ν, y∈S := h₂
  filter_upwards [ha,null_slices hf hd hk hg he] with y hy hf'
  refine measure_mono_null ?_ hf'
  rintro x ⟨hx,hxy⟩
  exact ⟨⟨show f x∈S by rw [show f x=y from hxy]; exact hy,hx⟩,hxy⟩

theorem real_slices {p : X → ℝ} {s : ℝ}
    (hf : LipschitzWith 1 p) (hs : 1<s) (hm : (μH[s]).restrict E ≪ μ)
    (hp : μ.map p ⟂ₘ volume) :
    ∀ᵐ y ∂volume, μH[s-1] (E ∩ p ⁻¹' {y})=0 := by
  have hg : Growth (volume : Measure ℝ) (1:ℝ) := by
    intro A
    rw [ENNReal.rpow_one]
    exact Real.volume_le_diam A
  exact singular_slices hf (sub_pos.mpr hs) zero_le_one hg
    (by rw [sub_add_cancel]; exact hm) hp

end FibreCost
