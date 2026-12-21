import EntropyIncrements.GaussData
import EntropyIncrements.Heat.Curvature
import EntropyIncrements.Countable.SmoothLimit

/-!
# A smooth profile from uniform approximations

Positivity cannot be deduced from pointwise convergence of the positive
score norms alone. We transfer a lower bound between two times, then use
the limit at the low-amplitude end. The laws may vary with the index.
-/

noncomputable section
open Filter Finset Real
open scoped Topology
namespace EntropyIncrements.Gauss
open Correlated

theorem fisher_lower {Ω : Type*} [Fintype Ω] (w Y : Ω → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) {s t : ℝ} (hst : s ≤ t) :
    exp (2*(s-t)) * fisher w Y s ≤ fisher w Y t := by
  let q := exp (2*(s-t))
  have hq : q ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨exp_pos _, exp_le_one_iff.mpr (by linarith only [hst])⟩
  let B := correlatedPair q hq
  have ht : B.ρ * exp t = exp s := by
    have h := shifted_time hq s
    rwa [show s - log q / 2 = t by unfold q; rw [log_exp]; ring] at h
  have hi : Independent w Y (fun _ => 0) := by
    intro F
    rw [← sum_mul, hs, one_mul]
  have h := joint_sq B hw (sample_memLp w Y hw hs t) (sample_memLp w Y hw hs s)
  rw [score_joint B hw hs hi (fun i => (add_zero (Y i)).symm) t s ht, energy_sample,
    energy_sample, mul_pow, show B.ρ^2 = q from sq_sqrt hq.1.le, sq, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (fisher_pos w Y hw hs s)

theorem uniform_endpoint {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {L : Filter ℝ}
    {a : ℕ → ℝ} {b : ℝ} (h : TendstoUniformly F f atTop)
    (ha : Tendsto a atTop (𝓝 b)) (hf : ∀ n, Tendsto (F n) L (𝓝 (a n))) :
    Tendsto f L (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hl⟩ := ((Metric.tendstoUniformly_iff.mp h _ he).and
    (Metric.tendsto_nhds.mp ha _ he)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hf n) _ he] with t ht
  exact (dist_triangle (f t) (F n t) b).trans_lt (by
    linarith only [hn t, ht, hl, dist_triangle (F n t) (a n) b])

section Limit

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (w Y : ∀ n, Ω n → ℝ)
    (hw : ∀ n i, 0 < w n i) (hs : ∀ n, ∑ i, w n i = 1)
include hw hs

theorem fisher_limit_pos {M : ℝ → ℝ}
    (hm : ∀ t, Tendsto (fun n => fisher (w n) (Y n) t) atTop (𝓝 (M t)))
    (hl : Tendsto M atBot (𝓝 1)) (t : ℝ) : 0 < M t := by
  obtain ⟨s, hst, hp⟩ := ((eventually_le_atBot t).and
    (hl.eventually (lt_mem_nhds zero_lt_one))).exists
  exact lt_of_lt_of_le (mul_pos (exp_pos _) hp)
    (le_of_tendsto_of_tendsto' ((hm s).const_mul (exp (2*(s-t)))) (hm t)
      (fun n => fisher_lower _ _ (hw n) (hs n) hst))

theorem smooth_channel_limit {F : ℝ → ℝ} {H : ℝ}
    (hu : TendstoUniformly (fun n => curve (w n) (Y n)) F atTop)
    (hh : Tendsto (fun n => entropy (w n) (Y n)) atTop (𝓝 H)) :
    ∃ P : Profile H, P.F = F ∧ ContDiff ℝ 1 P.M ∧
      ∀ t, Tendsto (fun n => fisher (w n) (Y n) t) atTop (𝓝 (P.M t)) := by
  let f := fun n t => 1 - fisher (w n) (Y n) t
  let g := fun n t => -deriv (fisher (w n) (Y n)) t
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (f n) (g n t) t :=
    (((fisher_contDiff _ _ (hw n) (hs n)).differentiable_one t).hasDerivAt).const_sub 1
  have hb (n : ℕ) (t : ℝ) : |g n t| ≤ (fisherCurvatureBound : ℝ) := by
    simpa only [g, abs_neg] using fisher_deriv_bound (w n) (Y n) (hw n) (hs n) t
  have hl (n : ℕ) (x y : ℝ) :
      |g n x - g n y| ≤ (fisherCurvatureBound : ℝ) * |x-y| := by
    rw [← Real.dist_eq]
    simpa only [g, dist_neg_neg, Real.dist_eq] using
      (fisher_deriv_lipschitz (w n) (Y n) (hw n) (hs n)).dist_le_mul x y
  obtain ⟨a,b,ha,_,hF,hd',hc⟩ := smooth_limit
    (fun n => curve_derivative (w n) (Y n) (hw n) (hs n)) hd hb hl hu
  let M := fun t => 1 - a t
  have hM : ContDiff ℝ 1 M := by
    have hda : deriv a = b := funext fun t => (hd' t).deriv
    have hca : ContDiff ℝ 1 a :=
      contDiff_one_iff_deriv.mpr ⟨fun t => (hd' t).differentiableAt, hda.symm ▸ hc⟩
    exact contDiff_const.sub hca
  have hum : TendstoUniformly (fun n => fisher (w n) (Y n)) M atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp ha ε hε] with n hn
    intro t
    rw [Real.dist_eq, show M t - fisher (w n) (Y n) t = -(a t - f n t) by
      unfold M f
      ring, abs_neg, ← Real.dist_eq]
    exact hn t
  have hleft : Tendsto M atBot (𝓝 1) :=
    uniform_endpoint hum tendsto_const_nhds (fun n => fisher_start _ _ (hw n) (hs n))
  exact ⟨{
    F := F
    M := M
    derivative := fun t => by simpa only [M, sub_sub_cancel] using hF t
    continuous := hM.continuous
    start := uniform_endpoint hu tendsto_const_nhds (fun n => curve_start _ _ (hw n) (hs n))
    finish := uniform_endpoint hu hh (fun n => curve_finish _ _ (hw n) (hs n))
    left := hleft
    right := uniform_endpoint hum tendsto_const_nhds (fun n => fisher_finish _ _ (hw n) (hs n))
    unit := fun t => ⟨fisher_limit_pos w Y hw hs hum.tendsto_at hleft t,
      le_of_tendsto' (hum.tendsto_at t) (fun n => fisher_le_one _ _ (hw n) (hs n) t)⟩
  }, rfl, hM, hum.tendsto_at⟩

end Limit

end EntropyIncrements.Gauss
