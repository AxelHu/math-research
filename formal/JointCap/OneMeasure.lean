import JointCap.Density
import JointCap.DensityLaw
import JointCap.GridMargin

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

/-- The finite-order common measure statement with both expressions for
the negative moment. The density determines ν, and μ and ν have the same
null sets. All positive radii are allowed. -/
def OneMeasure (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V) (δ q v C : ℝ) : Prop :=
  ∃ (f : Test V) (ν : Measure V), ν = f.law μ ∧ IsFiniteMeasure ν ∧
    ν ≤ μ ∧ μ ≪ ν ∧ (∀ᵐ x ∂μ, 0 < f.val x) ∧
    Integrable (fun x => f.val x ^ (1 - q)) μ ∧
    Integrable (fun x => (μ.rnDeriv ν x).toReal ^ q) ν ∧
    (∫ x, f.val x ^ (1 - q) ∂μ) = (∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν) ∧
    ∀ P ∈ K, ∀ (F : V → Y) (y : Y) (r : ℝ), 0 < r → Near X P F δ →
      ν.real (Tube X F y r) ≤ C * r ^ v

theorem CommonDensity.one_measure [IsFiniteMeasure μ] {C : ℝ}
    (h : CommonDensity μ K X η q v C) :
    OneMeasure μ K X η q v C := by
  obtain ⟨f, hpos, hn, hT⟩ := h
  obtain ⟨hi, he⟩ := f.law_moment hpos hn
  refine ⟨f, f.law μ, rfl, isFiniteMeasure_of_le μ (f.law_le μ), f.law_le μ, f.law_ac hpos,
    hpos, hn, hi, he.symm, ?_⟩
  intro P hp F y r hr hf
  have hb := hT P hp F y (-log r) hf
  rw [neg_neg, exp_log hr, neg_mul_neg, mul_comm v] at hb
  rw [f.law_real _, rpow_def_of_pos hr]
  exact hb

variable [BorelSpace V] [IsProbabilityMeasure μ]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {a : Family V}

/-- The common measure theorem for 1 < q < ∞ from strict pointwise upper
dimensions. Compactness produces a uniform exponent strictly above v. -/
theorem one_measure (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hq : 1 < q) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ w > v, ∃ δ > 0, ∃ C > 0, OneMeasure μ K X δ q w C := by
  obtain ⟨_, _, w, _, hb, hH₀, hH, hw, hg⟩ :=
    gridGaps_gain ha hp ht hK hne hX hμ (zero_le_one.trans hq.le) hd
  obtain ⟨δ, hδ, C, hC, hf⟩ := grid_density ha hp hx hX hμ hb hH₀ hH hK hq (hv.trans hw.le) hg
  exact ⟨w, hw, δ, hδ, C, hC, hf.one_measure⟩

theorem shannon_one_measure (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hv : 0 ≤ v) (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P 1) :
    ∃ w > v, ∃ δ > 0, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ C > 0, OneMeasure μ K X δ (1 + α) w C := by
  obtain ⟨_, _, w, _, hb, hH₀, hH, hw, hg⟩ :=
    gridGaps_gain ha hp ht hK hne hX hμ zero_le_one hd
  obtain ⟨δ, hδ, he⟩ := shannon_density ha hp hx hX hμ hb hH₀ hH hK (hv.trans hw.le) hg
  refine ⟨w, hw, δ, hδ, ?_⟩
  filter_upwards [he] with α hα
  obtain ⟨C, hC, hf⟩ := hα
  exact ⟨C, hC, hf.one_measure⟩
end JointCap
