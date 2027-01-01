import Interaction.Mixed

/-! # Moving caps and finite layers through affine branches -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Caps

open BranchLaw
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {e : X ≃ᵐ X} {p J R : ℝ} {f g : X → ℝ} {G : ℕ → X → ℝ≥0∞}

def cap (ν : Measure X) (R : ℝ) (f : X → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (min (f x) R) ∂ν

def place (p J : ℝ) (e : X ≃ᵐ X) (f : X → ℝ) (x : X) := p/J * f (e.symm x)

lemma place_meas (p J : ℝ) (e : X ≃ᵐ X) (hf : Measurable f) :
    Measurable (place p J e f) :=
  measurable_const.mul (hf.comp e.symm.measurable)

lemma cap_map (hp : 0 < p) (hj : 0 < J) (hd : ν.map e = ENNReal.ofReal J⁻¹ • ν)
    (hf : Measurable f) (R : ℝ) :
    cap ν R (place p J e f) = ENNReal.ofReal p * cap ν (R * J / p) f := by
  let h := fun x ↦ ENNReal.ofReal (min (f x) (R * J / p))
  have hm : Measurable h := (hf.min measurable_const).ennreal_ofReal
  have hh := substitute hp.le hd hm MeasurableSet.univ
  rw [preimage_univ,← density_mass,← density_mass] at hh
  refine Eq.trans ?_ hh
  apply lintegral_congr
  intro x
  unfold place carried h
  rw [← ENNReal.ofReal_mul (div_pos hp hj).le,mul_min_of_nonneg _ _ (div_pos hp hj).le,
    show p / J * (R * J / p) = R by field_simp]

lemma cap_joint {T : Type*} [MeasurableSpace T] [SFinite ν] {Y : T → X → ℝ}
    (hm : Measurable (Function.uncurry Y)) (R : ℝ) :
    Measurable (fun b ↦ cap ν R (Y b)) :=
  (hm.min (measurable_const (a := R))).ennreal_ofReal.lintegral_prod_right'

lemma cap_le {K : Set X} (hk : MeasurableSet K) (h : ∀ᵐ x ∂ν, f x ≠ 0 → x ∈ K)
    (R : ℝ) : cap ν R f ≤ ENNReal.ofReal R * ν K := by
  calc
    _ ≤ ∫⁻ x, K.indicator (fun _ ↦ ENNReal.ofReal R) x ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      by_cases ho : x ∈ K
      · rw [indicator_of_mem ho]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      rw [indicator_of_notMem ho,not_not.mp (mt hx ho)]
      exact (ENNReal.ofReal_eq_zero.mpr (min_le_left _ _)).le
    _ = _ := by rw [lintegral_indicator hk,setLIntegral_const]

end Caps

section Replacing

open BranchLaw
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {e : X ≃ᵐ X} {p J R : ℝ} {f g : X → ℝ} {G : ℕ → X → ℝ≥0∞}
variable [MetricSpace X] [SigmaFinite ν] {η : Measure X} {K : Set X} (g₀ : Layers ν η K G)

include g₀

lemma replace_layer (n : ℕ) (R : ℝ) :
    cap ν R (Recovery.profile G) ≤ cap ν R (level G n) +
      ENNReal.ofReal R * ENNReal.ofReal (exp (-(n:ℝ)) * ν.real K) := by
  obtain ⟨E,he,hv,hh⟩ := stabilizes g₀ n
  have hm := ((level_meas g₀ n).min (measurable_const (a := R))).ennreal_ofReal
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (min (level G n x) R) +
          E.indicator (fun _ ↦ ENNReal.ofReal R) x ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [hh] with x hx
      by_cases ho : x ∈ E
      · rw [indicator_of_mem ho]
        exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans le_add_self
      rw [hx ho,indicator_of_notMem ho,add_zero]
    _ ≤ _ := by
      rw [lintegral_add_left hm,lintegral_indicator he,setLIntegral_const]
      exact add_le_add le_rfl (mul_le_mul_right hv _)

lemma replace_place (hp : 0 < p) (hj : 0 < J)
    (hd : ν.map e = ENNReal.ofReal J⁻¹ • ν) (n : ℕ) (R : ℝ) :
    cap ν R (place p J e (Recovery.profile G)) ≤ cap ν R (place p J e (level G n)) +
      ENNReal.ofReal (R*J) * ENNReal.ofReal (exp (-(n:ℝ)) * ν.real K) := by
  rw [cap_map hp hj hd (profile_meas g₀),cap_map hp hj hd (level_meas g₀ n)]
  refine (mul_le_mul_right (replace_layer g₀ n (R*J/p)) _).trans_eq ?_
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne']

end Replacing

section Paid

open BranchLaw
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {e : X ≃ᵐ X} {p J R : ℝ} {f g : X → ℝ} {G : ℕ → X → ℝ≥0∞}

lemma move_density (hp : 0 ≤ p) (hd : ν.map e = ENNReal.ofReal J⁻¹ • ν)
    {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) {Y : Ω → X} (hy : Measurable Y)
    {g : X → ℝ≥0∞} (hm : Measurable g) (he : ν.withDensity g = σ.map Y) :
    ν.withDensity (carried p J e g) = (ENNReal.ofReal p • σ).map (e ∘ Y) := by
  rw [Measure.map_smul,← Measure.map_map e.measurable hy]
  ext E hE
  rw [substitute hp hd hm hE,he,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply e.measurable hE]

lemma level_bound (hp : 0 < p) (hj : 0 < J) (e : X ≃ᵐ X)
    (G : ℕ → X → ℝ≥0∞) (m : ℕ) (x : X) :
    ENNReal.ofReal (place p J e (level G m) x) ≤ carried p J e (G m) x := by
  rw [place,carried,level,ENNReal.ofReal_mul (div_pos hp hj).le]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

variable [MetricSpace X] [SigmaFinite ν] {η : Measure X} {K : Set X}

lemma below (hp : 0 < p) (hj : 0 < J) (hd : ν.map e = ENNReal.ofReal J⁻¹ • ν)
    (hg : Layers ν η K G) (n : ℕ) :
    ∀ᵐ x ∂ν, place p J e (level G n) x ≤ place p J e (Recovery.profile G) x := by
  filter_upwards [backward hj hd (level_le hg n)] with x hx
  exact mul_le_mul_of_nonneg_left hx (div_pos hp hj).le

end Paid

end Interaction
end
