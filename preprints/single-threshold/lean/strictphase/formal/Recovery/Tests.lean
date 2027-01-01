import Recovery.Profile
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # From positive Lipschitz tests to weak convergence -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Recovery
open FlagRecovery.Barrier Heights Slices
open scoped BoundedContinuousFunction

section Positive

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {K : Set X}
    {ν μ : Measure X} {f : X →ᵇ ℝ}

omit [MeasurableSpace X] in
lemma rescale (K : Set X) (f : X →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ (g : X →ᵇ ℝ) (d c : ℝ), Test K g ∧ ∀ x, f x = d * g x - c := by
  let d : ℝ := 2 * ‖f‖ + L + 1
  let g := d⁻¹ • (f + BoundedContinuousFunction.const X ‖f‖)
  have hd : 0 < d := by unfold d; positivity
  have hg (x : X) : g x = d⁻¹ * (f x + ‖f‖) := rfl
  have hb (x : X) : |f x| ≤ ‖f‖ := (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm x)
  have hp (x : X) : 0 ≤ g x := by
    rw [hg]
    exact mul_nonneg (inv_nonneg.mpr hd.le) (by linarith only [(abs_le.mp (hb x)).1])
  refine ⟨g,d,‖f‖,⟨hp,?_,zero_le_one,?_⟩,?_⟩
  · apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hp x),hg,inv_mul_le_iff₀ hd]
    unfold d
    linarith only [(abs_le.mp (hb x)).2,L.coe_nonneg]
  · intro x _ y _
    rw [hg,hg,← mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_pos (inv_pos.mpr hd),
      inv_mul_le_iff₀ hd,one_mul,← Real.dist_eq]
    exact (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
      (by unfold d; linarith only [norm_nonneg f]) dist_nonneg)
  intro x
  rw [hg,← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul,add_sub_cancel_right]

lemma signed [BorelSpace X] (K : Set X) (f : X → ℝ)
    (hb : ∃ C, ∀ x y, dist (f x) (f y) ≤ C)
    (hf : ∃ L, LipschitzWith L f) :
    ∃ (g : X →ᵇ ℝ) (d c : ℝ), Test K g ∧ ∀ m : FiniteMeasure X,
      (∫ x, f x ∂(m : Measure X)) = d * mean m g - m.mass * c := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨g,d,c,hg,h⟩ := rescale K ⟨⟨f,hL.continuous⟩,hb⟩ hL
  refine ⟨g,d,c,hg,fun m ↦ ?_⟩
  rw [show f = fun x ↦ d * g x - c from funext h,
    integral_sub ((g.integrable _).const_mul d) (integrable_const c),
    integral_const_mul,integral_const,smul_eq_mul,Measure.real,← m.ennreal_mass,ENNReal.coe_toReal]
  rfl

end Positive

section Normalize

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {K : Set X}
    {ν μ : Measure X} {f : X →ᵇ ℝ}
variable [BorelSpace X] {ι : Type*} {l : Filter ι}
    {M : ι → FiniteMeasure X} {m : FiniteMeasure X}

def Testing (K : Set X) (l : Filter ι) (M : ι → FiniteMeasure X) (m : FiniteMeasure X) :=
  ∀ f : X →ᵇ ℝ, Test K f → Tendsto (fun i ↦ mean (M i) f) l (𝓝 (mean m f))

variable (h : Testing K l M m)

omit [BorelSpace X] in
include h in
theorem mass_limit : Tendsto (fun i ↦ ((M i).mass : ℝ)) l (𝓝 (m.mass : ℝ)) := by
  let f : X →ᵇ ℝ := BoundedContinuousFunction.const X 1
  have hf : Test K f := by
    refine ⟨fun _ ↦ zero_le_one,(BoundedContinuousFunction.norm_const_le _).trans_eq norm_one,
      zero_le_one,fun _ _ _ _ ↦ ?_⟩
    simp [f,dist_nonneg]
  have eq (a : FiniteMeasure X) : mean a f = a.mass := by
    unfold mean
    rw [show (⇑f) = fun _ ↦ (1:ℝ) from rfl,integral_const,smul_eq_mul,mul_one,Measure.real,
      ← a.ennreal_mass,ENNReal.coe_toReal]
  simpa only [eq] using h f hf

omit [BorelSpace X] [MetricSpace X] in
lemma normalized [Nonempty X] (m : FiniteMeasure X) (hp : (m.mass : ℝ) ≠ 0)
    (f : X → ℝ) :
    (∫ x, f x ∂(m.normalize : Measure X)) =
      (m.mass : ℝ)⁻¹ * ∫ x, f x ∂(m : Measure X) := by
  have hm := mt m.mass_zero_iff.mpr (fun hm ↦ hp (by rw [hm]; rfl))
  rw [m.toMeasure_normalize_eq_of_nonzero hm,integral_smul_nnreal_measure]
  change ((m.mass⁻¹ : ℝ≥0) : ℝ) * _ = _
  rw [NNReal.coe_inv]

include h in
theorem weak [l.IsCountablyGenerated] [Nonempty X] (hp : (m.mass : ℝ) ≠ 0) :
    Tendsto M l (𝓝 m) := by
  have ht := mass_limit h
  refine FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
    (tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_) (NNReal.tendsto_coe.mp ht)
  intro f hb hf
  obtain ⟨g,d,c,hg,he⟩ := signed K f hb hf
  rw [normalized m hp,he]
  refine ((ht.inv₀ hp).mul (((h g hg).const_mul d).sub (ht.mul_const c))).congr' ?_
  filter_upwards [ht.eventually_ne hp] with i hi
  rw [normalized _ hi,he]

end Normalize

end Recovery
end
