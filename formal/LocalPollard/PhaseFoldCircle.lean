import LocalPollard.Uniform
import LocalPollard.Periodic
import LocalPollard.ArcRealPhase

/-! A circular lower bound for actual profiles. Only the target must be periodic. -/

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.PhaseFold

open Arc PeriodicScore

variable {P Q T : ℝ → ℝ} {n : ℕ} {h : ℝ}

def mean (P : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, P x

def cost (P Q T : ℝ → ℝ) : ℝ := mean (row P Q T)

theorem mean_mem (hp : Profile P) : mean P ∈ Icc (0 : ℝ) 1 := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun x _ => hp.nn x), ?_⟩
  have h := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
    (hp.ii _ _) (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => hp.top x)
  simpa only [mean, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] using h

private def wrap (P : ℝ → ℝ) (x : ℝ) : ℝ := P (1 - Int.fract (1-x))

private theorem wrap_profile (hp : Profile P) : Profile (wrap P) :=
  hp.comp (g := fun x => 1 - Int.fract (1-x))
    (measurable_const.sub (measurable_const.sub measurable_id).fract)

private theorem wrap_periodic (P : ℝ → ℝ) : Function.Periodic (wrap P) 1 := by
  intro x
  unfold wrap
  rw [← sub_sub, Int.fract_sub_one]

private theorem wrap_eq (P : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    wrap P x = P x := by
  rw [wrap, Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hx.2, sub_lt_self _ hx.1⟩, sub_sub_cancel]

private theorem wrap_mass (hp : Profile P) (hn : 0 < (n : ℝ)) :
    mass (onUnit (wrap P) n) = mean P := by
  rw [mass, onUnit, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    repeated_integral (wrap_profile hp) (wrap_periodic P) hn, mean]
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  exact wrap_eq P hx

private theorem wrap_cost (hp : Profile P) (hq : Profile Q) (ht : Profile T)
    (ft : Function.Periodic T 1) (hn : 0 < (n : ℝ)) :
    triple (onUnit (wrap P) n) (onUnit (wrap Q) n) (fun z => T (n*z)) =
      cost P Q T := by
  rw [repeated_triple (wrap_profile hp) (wrap_profile hq) ht
    (wrap_periodic P) (wrap_periodic Q) ft hn, cost, mean]
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only [row]
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  dsimp only
  rw [wrap_eq P hx, wrap_eq Q hy]

private theorem dilated_test (ht : Profile T) (ft : Function.Periodic T 1)
    (hn : 0 < (n : ℝ)) (he : (n : ℝ)*h = 1) :
    Tested (fun z => T (n*z)) h (mean T) := by
  intro u _ _
  have hd := intervalIntegral.smul_integral_comp_mul_left
    (a := u) (b := u+h) T (n : ℝ)
  rw [smul_eq_mul, mul_add, he, full_period ht ft] at hd
  apply le_of_mul_le_mul_left _ hn
  unfold block
  rw [hd, mul_left_comm, he, mul_one]
  exact le_rfl

theorem circle (hp : Profile P) (hq : Profile Q) (ht : Profile T)
    (ft : Function.Periodic T 1) :
    arcCost (mean P) (mean Q) (mean T) ≤ cost P Q T := by
  rw [ArcReal.arcCost_eq]
  by_contra! h
  let D := sharpCost (mean P) (mean Q) (mean T) - cost P Q T
  have hD : 0 < D := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 + mean T) / D)
  have ha := mean_mem ht
  have hn' : (0 : ℝ) < n := lt_trans (div_pos (by linarith only [ha.1]) hD) hn
  have he : (n : ℝ)*(1/n) = 1 := by field_simp
  have hi := pollard_uniform (onUnit_band (wrap_profile hp) n)
    (onUnit_band (wrap_profile hq) n)
    (ht.comp (g := fun z => n*z) (measurable_const.mul measurable_id))
    (one_div_pos.mpr hn') he ha.1 ha.2 (dilated_test ht ft hn' he)
  rw [wrap_mass hp hn', wrap_mass hq hn', wrap_cost hp hq ht ft hn'] at hi
  have hs : (2+mean T)*(1/n) < D := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hn', mul_comm D]
    exact (div_lt_iff₀ hD).mp hn
  exact (not_le.mpr hs) (sub_le_iff_le_add'.mpr hi)

end LocalPollard.PhaseFold
