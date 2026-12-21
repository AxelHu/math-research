import LocalPollard.PeriodicScoreEnvelope

/-! Uniform asymptotics of the finite-dimensional suprema, and the fixed
triple as an actual choice of parameters of this optimization problem. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

open Filter
open scoped Topology

variable {θ h : ℝ}

/-- A reciprocal mesh h = 1/n gives the required period 1/(n+θ). -/
theorem shortPeriod_reciprocal (hθ : 0 ≤ θ) (hh : 0 < h) {n : ℝ} (hn : n*h = 1) :
    shortPeriod θ h = 1/(n+θ) := by
  have he : 1+θ*h = (n+θ)*h := by linarith only [hn]
  have hd : 0 < 1+θ*h := by positivity
  have hp : 0 < n := pos_of_mul_pos_left (by linarith only [hn] : 0 < n*h) hh.le
  apply (eq_div_iff (by positivity : n+θ ≠ 0)).mpr
  have hk : shortPeriod θ h * (1+θ*h) = h := div_mul_cancel₀ _ hd.ne'
  rw [he] at hk
  exact mul_right_cancel₀ hh.ne' (by linarith only [hk])

private theorem fixed_weight (hh : 0 ≤ h) :
    shortPeriod (3/8) h * (1+3*h/8) = h ∧
    (1-3/8*shortPeriod (3/8) h)*(1+3*h/8) = 1 := by
  have hd : 0 < 1+(3/8)*h := by positivity
  have he : shortPeriod (3/8) h * (1+3/8*h) = h := div_mul_cancel₀ _ hd.ne'
  constructor <;> linarith only [he]

theorem fixed_in_model (hh : h ∈ Icc (0 : ℝ) 1) :
    foldedMass (3/8) (shortPeriod (3/8) h) (fixedB h) = 5/8 ∧
    window (3/8) h (fixedA h) = 1/4 ∧
    layerCost (3/8) (shortPeriod (3/8) h) (fixedB h) (fixedB h) (fixedA h) = fixedCost h := by
  obtain ⟨hb,ha⟩ := fixed_admissible hh
  obtain ⟨hr,hl⟩ := fixed_weight hh.1
  have hd : 0 < 1+3*h/8 := by linarith only [hh.1]
  have hu : fixedA h + 3/8*h ≤ 1 := by linarith only [ha.2]
  refine ⟨?_,?_,?_⟩
  · rw [foldedMass_eq,min_eq_right hb.1,splitMass,← (fixed_masses hh.1).1]
    apply (eq_div_iff hd.ne').mpr
    rw [add_mul,mul_right_comm _ (fixedB h),hl,mul_right_comm _ (3/8) _,hr,one_mul]
  · rw [window_unsaturated (by norm_num) hh.1 hu, ← (fixed_masses hh.1).2]
    apply (eq_div_iff hd.ne').mpr
    rw [mul_assoc,hl,mul_one]
  · rw [layerCost,min_eq_right hb.1,arcCost_swap (fixedB h) (3/8),fixedCost]
    apply (eq_div_iff (pow_ne_zero 2 hd.ne')).mpr
    let r := shortPeriod (3/8) h
    let L := 1-3/8*r
    let D := 1+3*h/8
    have he (A B C : ℝ) :
        (L^2*A + r*L*(B+B) + r^2*C)*D^2 = A + 2*h*B + h^2*C := by
      calc
        _ = (L*D)^2*A + 2*(r*D)*(L*D)*B + (r*D)^2*C := by ring
        _ = _ := by
          rw [show r*D = h from hr,show L*D = 1 from hl]
          ring
    exact he _ _ _

theorem fixed_ratio_model (hh : h ∈ Icc (0 : ℝ) 1) :
    shortRatio (3/8) h (fixedB h) (fixedB h) (fixedA h) = normalizedGap h := by
  obtain ⟨hp,ha,hj⟩ := fixed_in_model hh
  rw [shortRatio,layerGap,hp,ha,hj,normalizedGap]

/-- Uniformity also permits phases varying with scale, with no convergence
assumption on those phases. -/
theorem uniform_errors {ι : Type*} {l : Filter ι} {θ h : ι → ℝ}
    (hθ : ∀ᶠ i in l, θ i ∈ Icc (0 : ℝ) 1) (hh : ∀ᶠ i in l, h i ∈ Ioc (0 : ℝ) 1)
    (hlim : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => sSup (envelope (θ i) (h i) (h i) id) - periodValue (θ i)) l (𝓝 0) ∧
    Tendsto (fun i => sSup (envelope (θ i) (shortPeriod (θ i) (h i)) (h i)
      (window (θ i) (h i))) - shortValue (θ i)) l (𝓝 0) := by
  apply And.intro <;> apply Metric.tendsto_nhds.mpr <;> intro ε hε <;>
    filter_upwards [hθ,hh,Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)] with i ht hi he
  · obtain ⟨hl,hu⟩ := exact_envelope_bounds ht hi
    rw [Real.dist_eq,sub_zero] at he ⊢
    exact abs_lt.mpr ⟨by linarith only [hl,le_abs_self (h i),he,hε],
      by linarith only [hu,le_abs_self (h i),he,hε]⟩
  · obtain ⟨hl,hu⟩ := short_envelope_bounds ht hi
    rw [Real.dist_eq,sub_zero] at he ⊢
    exact abs_lt.mpr ⟨by linarith only [hl,le_abs_self (h i),he,hε],
      by linarith only [hu,le_abs_self (h i),he,hε]⟩

end LocalPollard.PeriodicScore
