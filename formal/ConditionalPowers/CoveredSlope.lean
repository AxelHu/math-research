import ConditionalPowers.FibreMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Upper local dimension from finite-scale covers. At each scale the
part of a light cell can be covered by a ball centered at a point in the
cell with at most the prescribed mass. The resulting summable bound is
the last step of the upper conditional-dimension argument. -/

noncomputable section
open MeasureTheory Metric Filter Topology Set Real
open scoped ENNReal

namespace ConditionalPowers.CoveredSlope

open FibreMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable (ν : Measure X) [IsFiniteMeasure ν]

private theorem bad_cells (s : Set X) {r T : ℝ} (cent : Finset X)
    (cov : s ⊆ ⋃ x∈cent, ball x r) :
    ν {x ∈ s | ν.real (ball x (2*r))<T} ≤ (cent.card:ℝ≥0∞)*ENNReal.ofReal T := by
  classical
  let bad := {x ∈ s | ν.real (ball x (2*r))<T}
  have subset : bad ⊆ ⋃ x∈cent, bad∩ball x r := by
    intro z hz
    have hj := cov hz.1
    obtain ⟨c,hc⟩ := mem_iUnion.mp hj
    obtain ⟨hc,hm⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,hz,hm⟩⟩
  have per (c : cent) : ν (bad∩ball c r) ≤ ENNReal.ofReal T := by
    rcases (bad∩ball c r).eq_empty_or_nonempty with h|⟨z,hz⟩
    · simp [h]
    · have ht : ν.real (ball z (2*r))<T := hz.1.2
      have hsub : bad∩ball c r⊆ball z (2*r) := by
        intro y hy
        have h₁ := mem_ball.mp hy.2
        have h₂ := mem_ball.mp hz.2
        apply mem_ball.mpr
        linarith [dist_triangle_right y z c]
      apply (measure_mono hsub).trans
      have h := ENNReal.ofReal_le_ofReal ht.le
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
      exact h
  have hcov : bad⊆⋃ c : cent, bad∩ball c r := by
    intro z hz
    obtain ⟨c,hc⟩ := mem_iUnion.mp (subset hz)
    obtain ⟨hc,hc'⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,hc'⟩
  refine (measure_mono hcov).trans ((measure_iUnion_le _).trans ?_)
  exact (ENNReal.tsum_le_tsum per).trans_eq (by simp)

def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^n

private lemma dyadic_pos (n : ℕ) : 0<dyadic n := by unfold dyadic; positivity
private lemma dyadic_next (n : ℕ) : dyadic (n+1)=dyadic n/2 := by
  simp [dyadic,pow_succ,div_eq_mul_inv]

private theorem continuous_scale_lower {z : X} {d : ℝ} (hd : 0≤d)
    (h : ∀ᶠ n in atTop, dyadic (n+1)^d≤ν.real (ball z (dyadic n))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (1/4:ℝ)^d*r^d≤ν.real (ball z r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have tiny : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r ∧ r<dyadic N :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
      ((gt_mem_nhds (dyadic_pos N) : Iio (dyadic N)∈𝓝 0).filter_mono nhdsWithin_le_nhds)
  filter_upwards [tiny] with r hr
  have ht : Tendsto dyadic atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have existsN : ∃ n, dyadic n<r := (ht.eventually_lt_const hr.1).exists
  let n := Nat.find existsN
  have hn : dyadic n<r := Nat.find_spec existsN
  have hlate : N<n := by
    by_contra! hn'
    have he : dyadic N≤dyadic n := by
      rw [dyadic,dyadic,←rpow_natCast,←rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by exact_mod_cast hn')
    linarith [hr.2]
  have pre : r≤dyadic (n-1) := le_of_not_gt (Nat.find_min existsN (by omega : n-1<n))
  have hnear : r/2≤dyadic n := by
    have he := dyadic_next (n-1)
    rw [show n-1+1=n by omega] at he
    linarith
  have hnear' : r/4≤dyadic (n+1) := by rw [dyadic_next]; linarith
  calc
    _ = (r/4)^d := by rw [show r/4=(1/4:ℝ)*r by ring,mul_rpow (by norm_num) hr.1.le]
    _ ≤ dyadic (n+1)^d := rpow_le_rpow (by linarith [hr.1]) hnear' hd
    _ ≤ ν.real (ball z (dyadic n)) := hN n hlate.le
    _ ≤ _ := measureReal_mono (ball_subset_ball hn.le)

/-- An actual measure on a covered set has the upper local-slope bound
once the counts times the corresponding light-mass thresholds are
summable at all dyadic scales. -/
theorem ae_upper_slope_from_dyadic_covers {d : ℝ} (hd : 0≤d)
    (s : Set X) (full : ∀ᵐ z ∂ν, z∈s)
    (C : ℕ → Finset X) (cov : ∀ n, s⊆⋃ x∈C n, ball x (dyadic (n+1)))
    (hs : (∑' n, ((C n).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (n+1)^d))≠∞) :
    ∀ᵐ z ∂ν, ∀ b>d, ∀ᶠ r : ℝ in 𝓝[>] 0, localSlope ν z r < b := by
  let E (n : ℕ) := {x ∈ s | ν.real (ball x (2*dyadic (n+1)))<dyadic (n+1)^d}
  have e (n : ℕ) : ν (E n) ≤ ((C n).card:ℝ≥0∞)*ENNReal.ofReal (dyadic (n+1)^d) :=
    bad_cells ν s (C n) (cov n)
  have fin : (∑' n, ν (E n))≠∞ := ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum e)
  filter_upwards [ae_eventually_notMem fin,full] with z hz hzs
  have hmass : ∀ᶠ n in atTop, dyadic (n+1)^d≤ν.real (ball z (dyadic n)) := by
    filter_upwards [hz] with n h
    have h' : ¬ν.real (ball z (2*dyadic (n+1)))<dyadic (n+1)^d := fun hlt => h ⟨hzs,hlt⟩
    have e' : (2:ℝ)*dyadic (n+1)=dyadic n := by rw [dyadic_next]; ring
    rw [e'] at h'
    exact le_of_not_gt h'
  have hcont := continuous_scale_lower ν hd hmass
  intro b hb
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r ∧ r<1 :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds)
  have H0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := H0.rpow_const (.inr (sub_nonneg.mpr hb.le))
  rw [zero_rpow (sub_pos.mpr hb).ne'] at lim
  filter_upwards [hcont,small,lim.eventually_lt_const (show 0<(1/4:ℝ)^d by positivity)] with r h hr h₀
  have hpos : 0<(1/4:ℝ)^d*r^d := mul_pos (by positivity) (rpow_pos_of_pos hr.1 _)
  have hgt : r^b < ν.real (ball z r) := by
    have eq : r^b=r^(b-d)*r^d := by rw [←rpow_add hr.1]; congr 1; ring
    rw [eq]
    exact (mul_lt_mul_of_pos_right h₀ (rpow_pos_of_pos hr.1 _)).trans_le h
  rw [localSlope,div_lt_iff_of_neg (log_neg hr.1 hr.2)]
  have log' := (log_lt_log_iff (rpow_pos_of_pos hr.1 b) (hpos.trans_le h)).mpr hgt
  rwa [log_rpow hr.1] at log'

end ConditionalPowers.CoveredSlope
