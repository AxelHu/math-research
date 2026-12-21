import CurvedFibres.Averaged
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Returning from normalized coordinates

The exact cancellation of the two powers of the Jacobian does not require
a bound on the smallest radius of a cut.
-/

open MeasureTheory Metric Module Set
open scoped ENNReal

noncomputable section

namespace CurvedFibres

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y]

def jac (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ finrank ℝ Y)

def inflate (b : Y) (r : ℝ) (g : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  (jac Y r)⁻¹ * g (r⁻¹ • (y - b))

variable [MeasurableSpace Y] [BorelSpace Y] {L : Measure Y} [L.IsAddHaarMeasure]

theorem measurable_inflate (b : Y) (r : ℝ) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    Measurable (inflate b r g) :=
  measurable_const.mul (hg.comp ((measurable_id.sub measurable_const).const_smul r⁻¹))

theorem map_translate_dilate (L : Measure Y) [L.IsAddHaarMeasure] (b : Y)
    {r : ℝ} (hr : 0 < r) :
    L.map (fun y => b + r • y) = (jac Y r)⁻¹ • L := by
  have hm : Measurable fun y : Y => b + y := measurable_const.add measurable_id
  have hs : Measurable fun y : Y => r • y := measurable_const_smul r
  have h := Measure.map_map hm hs (μ := L)
  change Measure.map (fun y => b + y) (L.map (fun y => r • y)) =
    L.map (fun y => b + r • y) at h
  rw [← h, Measure.map_addHaar_smul L hr.ne', Measure.map_smul, map_add_left_eq_self]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr _)), ENNReal.ofReal_inv_of_pos (pow_pos hr _)]
  rfl

theorem setLIntegral_inflate (b : Y) {r : ℝ} (hr : 0 < r) {g : Y → ℝ≥0∞}
    (hg : Measurable g) {E : Set Y} (hE : MeasurableSet E) :
    (∫⁻ y in E, inflate b r g y ∂L) =
    ∫⁻ t in (fun y => b + r • y) ⁻¹' E, g t ∂L := by
  let h : Y → ℝ≥0∞ := fun y => g (r⁻¹ • (y - b))
  have hh : Measurable h :=
    hg.comp ((measurable_id.sub measurable_const).const_smul r⁻¹)
  have hf : Measurable fun y : Y => b + r • y :=
    measurable_const.add (measurable_const_smul r)
  have he := setLIntegral_map (μ := L) hE hh hf
  rw [map_translate_dilate L b hr, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul] at he
  simp only [h, add_sub_cancel_left, inv_smul_smul₀ hr.ne'] at he
  exact (lintegral_const_mul _ hh).trans he

theorem scaledMoment_inflate (b : Y) {r p : ℝ} (hr : 0 < r) (hp : 1 < p)
    (R : ℝ) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    scaledMoment L p (r * R) (inflate b r g) =
      (∫⁻ y, g y ^ p ∂L) * L (closedBall 0 R) ^ (p - 1) := by
  have hJ : jac Y r ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have hJ' : jac Y r ≠ ∞ := ENNReal.ofReal_ne_top
  have hv : (⨆ z, L (closedBall z (r * R))) = jac Y r * L (closedBall 0 R) := by
    simp only [Measure.addHaar_closedBall_mul_of_pos L _ hr R, iSup_const, jac]
  have hi : (∫⁻ y, inflate b r (fun t => g t ^ p) y ∂L) = ∫⁻ y, g y ^ p ∂L := by
    simpa only [preimage_univ, Measure.restrict_univ] using
      (setLIntegral_inflate (L := L) b hr (hg.pow_const p) MeasurableSet.univ)
  have hpow (y : Y) : inflate b r g y ^ p =
      (jac Y r ^ (p - 1))⁻¹ * inflate b r (fun t => g t ^ p) y := by
    rw [inflate, inflate, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp.le),
      ENNReal.inv_rpow, ← mul_assoc,
      ← ENNReal.mul_inv (Or.inr hJ') (Or.inr hJ)]
    have he : jac Y r ^ (p - 1) * jac Y r = jac Y r ^ p := by
      simpa only [ENNReal.rpow_one, sub_add_cancel] using
        (ENNReal.rpow_add (p - 1) 1 hJ hJ').symm
    rw [he]
  have ha : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  have hc := ENNReal.inv_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ) hJ' (p := p - 1)).ne'
    (ENNReal.rpow_ne_top_of_nonneg ha hJ')
  unfold scaledMoment
  simp only [hpow]
  rw [lintegral_const_mul _ (measurable_inflate b r (hg.pow_const p)), hi, hv,
    ENNReal.mul_rpow_of_nonneg _ _ ha]
  calc
    _ = ((jac Y r ^ (p - 1))⁻¹ * jac Y r ^ (p - 1)) *
        ((∫⁻ y, g y ^ p ∂L) * L (closedBall 0 R) ^ (p - 1)) := by ac_rfl
    _ = _ := by rw [hc, one_mul]

end CurvedFibres
