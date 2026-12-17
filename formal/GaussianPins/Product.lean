import GaussianPins.Law
import GaussianPins.Roots
import Mathlib.Probability.Independence.Integration

/-!
# Fourier recursion with the uniform product law

Instead of estimating an infinite product we run the zero recursion
forward, reaching the impossible value zero at frequency zero.
-/
noncomputable section
open MeasureTheory Measure Set Complex ProbabilityTheory Filter Topology
namespace GaussianPins

variable {m : ℕ} [NeZero m]

def dropOne (x : ℕ → Fin m) (j : ℕ) := x (j+1)

omit [NeZero m] in
lemma drop_meas : Measurable (dropOne (m := m)) :=
  measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)

lemma drop_map : (productLaw m).map dropOne = productLaw m := by
  have hi := (independent m).precomp (g := Nat.succ) Nat.succ_injective
  have he := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => measurable_pi_apply (Nat.succ i))).mp hi
  refine he.trans ?_
  simp only [productLaw,infinitePi_map_eval]

lemma head_tail : IndepFun (fun x : ℕ → Fin m => x 0) dropOne (productLaw m) := by
  let M (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → Fin m => x i) inferInstance
  have le (i : ℕ) : M i ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → Fin m)) :=
    (measurable_pi_apply i).comap_le
  have hi : iIndep M (productLaw m) := independent m
  have hd := indep_iSup_of_disjoint le hi
    (show Disjoint ({0} : Set ℕ) (Set.Ici 1) by simp)
  simp only [iSup_singleton] at hd
  let T := ⨆ i ∈ Ici (1 : ℕ), M i
  have ht : @Measurable (ℕ → Fin m) (ℕ → Fin m) T MeasurableSpace.pi dropOne := by
    apply measurable_pi_iff.mpr
    intro i
    exact Measurable.of_comap_le (le_iSup₂_of_le (i+1) (show i+1 ∈ Ici 1 from
      Nat.succ_pos _) le_rfl)
  exact indep_of_indep_of_le_right hd ht.comap_le

lemma mix_integral (f : Fin m → ℂ) (g : (ℕ → Fin m) → ℂ) (hg : Measurable g) :
    (∫ x, f (x 0) * g (dropOne x) ∂productLaw m) =
      ((∫ a, f a ∂symbol m) * ∫ y, g y ∂productLaw m) := by
  have hf : Measurable f := measurable_of_finite _
  have h := head_tail.comp hf hg
  have e := h.integral_mul_eq_mul_integral
    (hf.comp (show Measurable (fun x : ℕ → Fin m => x 0) from measurable_pi_apply _)).aestronglyMeasurable
    (hg.comp drop_meas).aestronglyMeasurable
  refine e.trans ?_
  change (∫ x, f (x 0) ∂productLaw m) * (∫ x, g (dropOne x) ∂productLaw m) = _
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
      ← integral_map drop_meas.aemeasurable hg.aestronglyMeasurable, drop_map,
      productLaw,Measure.infinitePi_map_eval]

lemma symbol_nonzero (f : Fin m → ℂ) (h : ∑ i, f i ≠ 0) :
    (∫ i, f i ∂symbol m) ≠ 0 := by
  have hr (a : Fin m) : (symbol m).real {a} = (m : ℝ)⁻¹ := by
    rw [measureReal_def,symbol,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  rw [integral_fintype Integrable.of_finite]
  simp only [hr, ← Finset.smul_sum]
  exact smul_ne_zero (inv_ne_zero (by exact_mod_cast (NeZero.ne m))) h

namespace System
variable (S : System m)

def tone (z : ℂ) (x : ℕ → Fin m) := wave (z * S.code x).re
def moment (z : ℂ) : ℂ := ∫ x, S.tone z x ∂productLaw m
def digitMoment (z : ℂ) : ℂ := ∫ i, wave (z*S.digit i).re ∂symbol m

omit [NeZero m] in
lemma tone_continuous (z : ℂ) : Continuous (S.tone z) :=
  wave_continuous.comp (Complex.continuous_re.comp (continuous_const.mul S.code_continuous))

lemma recurrence (z : ℂ) : S.moment z = S.digitMoment z * S.moment (z*S.b⁻¹) := by
  refine Eq.trans ?_ (mix_integral (fun i => wave (z*S.digit i).re)
    (S.tone (z*S.b⁻¹)) (S.tone_continuous _).measurable)
  unfold moment
  apply integral_congr_ae
  filter_upwards with x
  rw [tone,S.shift x,step,mul_add,Complex.add_re,wave_add,← mul_assoc]
  rfl

lemma moment_at_zero (z : ℕ → ℂ) (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun j => S.moment (z j)) atTop (𝓝 1) := by
  have e : (1 : ℂ) = ∫ _x : ℕ → Fin m, (1:ℂ) ∂productLaw m := by simp
  rw [e]
  refine tendsto_integral_of_dominated_convergence
    (F := fun j x => S.tone (z j) x) (fun _ => 1)
    (fun _ => (S.tone_continuous _).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n; filter_upwards with x; simp [tone]
  · filter_upwards with x
    have h := (wave_continuous.tendsto _).comp
      ((Complex.continuous_re.tendsto _).comp (hz.mul_const (S.code x)))
    simpa [Function.comp_def,tone] using h

lemma nonzero_moment (hb : lattice S.b) (hd : ∀ a, lattice (S.digit a))
    {t : ℕ} (hn : S.N = 5^t) (hm : ¬5 ∣ m) : S.moment 1 ≠ 0 := by
  intro hz
  have hzero (j : ℕ) : S.moment (S.b⁻¹ ^ j) = 0 := by
    induction j with
    | zero => simpa using hz
    | succ j ih =>
      have hne : S.digitMoment (S.b⁻¹ ^ j) ≠ 0 :=
        symbol_nonzero _ (sum_ne_zero (2*t*j) hm _ (fun i =>
          wave_power hb (hd i) (S.hb.trans hn) j))
      rw [S.recurrence] at ih
      rw [pow_succ]
      exact (mul_eq_zero.mp ih).resolve_left hne
  have he := S.moment_at_zero _ (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖S.b⁻¹‖ < 1 by rw [norm_inv,S.hb]; exact S.small))
  simp only [hzero] at he
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds he)

lemma integral_periodic (hb : lattice S.b) (hd : ∀ a, lattice (S.digit a))
    (k : ℕ) : S.moment (S.b ^ k) = S.moment 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : S.digitMoment (S.b ^ (k+1)) = 1 := by
      have h (a : Fin m) := wave_lattice ((hb.pow (k+1)).mul (hd a))
      simp only [digitMoment,h]
      simp
    rw [S.recurrence,hh,one_mul,pow_succ,mul_assoc,mul_inv_cancel₀ S.b_ne,mul_one,ih]

end System
end GaussianPins
