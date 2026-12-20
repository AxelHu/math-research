import RankTwoDynamics.TieOrbit

/-! A one-step identity for the concentration of the normalized
internal measure. The integrals include its diffuse part. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

/-- Mass of an internal atom, extended by zero to the extreme states. -/
def internalAtom (x : X) : ℝ :=
  bit (interiorSet D) x * internal D μ - degree μ Set.univ x

include op in
theorem internalAtom_measurable (hd : Measurable D.dim) : Measurable (internalAtom μ D) :=
  ((measurable_const.indicator (interior_measurable D hd)).mul_const _).sub
    (degree_measurable μ (D.measurable_crossings op hd) MeasurableSet.univ)

include op in
theorem internalAtom_eq (hd : Measurable D.dim) (h : D.dim ⊤ = 2) {x : X}
    (hx : x ∈ interiorSet D) : internalAtom μ D x = point μ x := by
  rw [internalAtom, bit, Set.indicator_of_mem hx, one_mul, degree_eq D op μ hd h hx]
  ring

theorem internalAtom_zero (h : D.dim ⊤ = 2) {x : X} (hx : x ∉ interiorSet D) :
    internalAtom μ D x = 0 := by
  rw [internalAtom, bit, Set.indicator_of_notMem hx, zero_mul, degree_zero D μ h hx, sub_zero]

include op in
theorem internalAtom_range (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (x : X) :
    0 ≤ internalAtom μ D x ∧ internalAtom μ D x ≤ 1 := by
  by_cases hx : x ∈ interiorSet D
  · rw [internalAtom_eq μ D op hd h hx]
    exact ⟨point_nonneg μ x, (point_le μ D hx).trans (internal_le D μ)⟩
  rw [internalAtom_zero μ D h hx]
  exact ⟨le_rfl, zero_le_one⟩

include op in
theorem internalAtom_mean (hd : Measurable D.dim) :
    (∫ x, internalAtom μ D x ∂(μ : Measure X)) = internal D μ ^ 2 - prob μ := by
  have hm := D.measurable_crossings op hd
  have hu := interior_measurable D hd
  have hi : Integrable (bit (interiorSet D)) (μ : Measure X) := (integrable_const _).indicator hu
  unfold internalAtom
  rw [integral_sub (hi.mul_const _) (degree_integrable μ hm MeasurableSet.univ),
    integral_mul_const, bit_mass hu, degree_mean μ hm, sq]
  rfl

/-- The exact excess over the tangent line at a proposed retention factor. -/
def concentrationGain (z : ℝ) (x : X) : ℝ :=
  bit (interiorSet D) x * (internalAtom μ D x + 2*z) * (keep μ x - z)^2

def tangentSlope (r z : ℝ) : ℝ := 2*z*(z-1+r)

theorem concentration_identity (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (z : ℝ) (x : X) :
    concentrationGain μ D z x =
      internalAtom (op.uncross μ) D x * keep μ x - z^2 * internalAtom μ D x -
        tangentSlope (internal D μ) z *
          (bit (interiorSet D) x * keep μ x - z * bit (interiorSet D) x) := by
  by_cases hx : x ∈ interiorSet D
  · rw [concentrationGain, internalAtom_eq μ D op hd h hx,
      internalAtom_eq _ D op hd h hx, point_step μ D op hd h hx,
      bit, Set.indicator_of_mem hx, keep, degree_eq D op μ hd h hx, tangentSlope]
    ring
  rw [concentrationGain, internalAtom_zero μ D h hx, internalAtom_zero _ D h hx,
    bit, Set.indicator_of_notMem hx]
  ring

theorem concentration_moment (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (z : ℝ) :
    Integrable (concentrationGain μ D z) (μ : Measure X) ∧
    (∫ x, concentrationGain μ D z x ∂(μ : Measure X)) =
      internal D (op.uncross μ)^2 - prob (op.uncross μ) -
      z^2 * (internal D μ^2 - prob μ) -
      tangentSlope (internal D μ) z * (internal D (op.uncross μ) - z * internal D μ) := by
  let U := interiorSet D
  have hu := interior_measurable D hd
  have hv : Measurable (bit U) := measurable_const.indicator hu
  have hi : Integrable (bit U) (μ : Measure X) := (integrable_const _).indicator hu
  have hm := keep_measurable μ (D.measurable_crossings op hd)
  have hA (ρ : ProbabilityMeasure X) := internalAtom_range ρ D op hd h
  have hB (ρ : ProbabilityMeasure X) := internalAtom_measurable ρ D op hd
  have ha : Integrable (internalAtom μ D) (μ : Measure X) :=
    bounded_integrable (hB μ) (fun x => (hA μ x).1) (fun x => (hA μ x).2) _
  let ν := op.uncross μ
  have hb : Integrable (fun x => internalAtom ν D x * keep μ x) (μ : Measure X) :=
    bounded_integrable ((hB ν).mul hm)
      (fun x => mul_nonneg (hA ν x).1 (keep_nonneg μ x))
      (fun x => mul_le_one₀ (hA ν x).2 (keep_nonneg μ x) (keep_le μ x)) _
  have hk : Integrable (fun x => bit U x * keep μ x) (μ : Measure X) :=
    bounded_integrable (hv.mul hm) (fun x => mul_nonneg (bit_nonneg _ _) (keep_nonneg μ x))
      (fun x => mul_le_one₀ (bit_le _ _) (keep_nonneg μ x) (keep_le μ x)) _
  have he := density μ D op hd h (internalAtom ν D) (hB ν)
    (fun x => (hA ν x).1) (fun x => (hA ν x).2) (fun _ hx => internalAtom_zero ν D h hx)
  have hf := density μ D op hd h (bit U) hv (bit_nonneg _) (bit_le _)
    (fun _ hx => Set.indicator_of_notMem hx _)
  rw [bit_mass hu] at hf
  rw [show concentrationGain μ D z = _ from funext (concentration_identity μ D op hd h z)]
  have hg : Integrable (fun x => internalAtom ν D x * keep μ x - z^2 * internalAtom μ D x)
      (μ : Measure X) := hb.sub (ha.const_mul (z^2))
  have hj : Integrable (fun x => bit U x * keep μ x - z * bit U x) (μ : Measure X) :=
    hk.sub (hi.const_mul z)
  refine ⟨hg.sub (hj.const_mul _), ?_⟩
  dsimp only
  erw [integral_sub hg (hj.const_mul _), integral_sub hb (ha.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub hk (hi.const_mul z),
    integral_const_mul, ← he, ← hf, bit_mass hu, internalAtom_mean μ D op hd,
    internalAtom_mean ν D op hd]
  rfl

end LinearRate.RankTwo
