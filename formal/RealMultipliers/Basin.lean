import RealMultipliers.Transport
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! An attracting fixed point of a holomorphic self-map of a bounded domain
attracts the entire domain. The proof uses Schwarz estimates on iterates. -/
noncomputable section
open Filter Set Topology Function Metric

namespace RealMultipliers

structure Attracting (Ω : Set ℂ) (f : ℂ → ℂ) (p : ℂ) : Prop where
  op : IsOpen Ω
  conn : IsPreconnected Ω
  bounded : Bornology.IsBounded Ω
  self : MapsTo f Ω Ω
  hol : AnalyticOnNhd ℂ f Ω
  inj : InjOn f Ω
  reg : ∀ z ∈ Ω, deriv f z ≠ 0
  mem : p ∈ Ω
  fixed : f p = p
  small : ‖deriv f p‖ < 1

theorem intermediate_rate {u : ℝ} (hu : 0 < u) (hs : u < 1) :
    ∃ b : ℝ, u < b ∧ b < 1 ∧ b ^ 2 < u := by
  have hO : IsOpen {t : ℝ | t ^ 2 < u} :=
    isOpen_lt (continuous_id.pow 2) continuous_const
  have hu' : u ∈ {t : ℝ | t ^ 2 < u} := by
    change u ^ 2 < u
    nlinarith
  obtain ⟨l, r, hr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hO.inter (isOpen_Iio (a := 1))).mem_nhds ⟨hu', hs⟩)
  obtain ⟨b, hb, hb'⟩ := exists_between hr.2
  have hm := hsub (show b ∈ Ioo l r from ⟨hr.1.trans hb, hb'⟩)
  exact ⟨b, hb, hm.2, hm.1⟩

namespace Attracting
variable {Ω : Set ℂ} {f : ℂ → ℂ} {p : ℂ} (A : Attracting Ω f p)
include A

theorem ne : deriv f p ≠ 0 := A.reg p A.mem

theorem iterate_hol (n : ℕ) : AnalyticOnNhd ℂ f^[n] Ω :=
  (A.hol.differentiableOn.iterate A.self n).analyticOnNhd A.op

theorem local_estimates :
    ∃ r b M : ℝ, 0 < r ∧ 0 < b ∧ 0 < M ∧ b < 1 ∧ b ^ 2 < ‖deriv f p‖ ∧
      ball p r ⊆ Ω ∧ ∀ z ∈ ball p r,
      dist (f z) p ≤ b * dist z p ∧
      ‖f z - p - deriv f p * (z - p)‖ ≤ M * dist z p ^ 2 := by
  have hpos := norm_pos_iff.mpr A.ne
  obtain ⟨b, hb, hb1, hb2⟩ := intermediate_rate hpos A.small
  have hf := (Complex.differentiableOn_dslope (A.op.mem_nhds A.mem)).mpr A.hol.differentiableOn
  have hff := (Complex.differentiableOn_dslope (A.op.mem_nhds A.mem)).mpr hf
  let D := dslope (dslope f p) p
  let M := ‖D p‖ + 1
  have h1 : ∀ᶠ z in 𝓝 p, ‖dslope f p z‖ < b :=
    (hf.continuousOn.continuousAt (A.op.mem_nhds A.mem)).norm.eventually
      (gt_mem_nhds (by simpa only [dslope_same] using hb))
  have h2 : ∀ᶠ z in 𝓝 p, ‖D z‖ < M :=
    (hff.continuousOn.continuousAt (A.op.mem_nhds A.mem)).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
    ((A.op.eventually_mem A.mem).and (h1.and h2))
  refine ⟨r, b, M, hr, hpos.trans hb, by unfold M; positivity, hb1, hb2,
    fun z hz => (hsub hz).1, fun z hz => ?_⟩
  have e₁ : (z - p) * dslope f p z = f z - p := by
    simpa [A.fixed] using sub_smul_dslope f p z
  have e₂ : (z - p) * D z = dslope f p z - deriv f p := by
    simpa [D, dslope_same] using sub_smul_dslope (dslope f p) p z
  constructor
  · rw [dist_eq_norm, ← e₁, norm_mul, dist_eq_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hsub hz).2.1.le (norm_nonneg _)
  · have e : f z - p - deriv f p * (z - p) = D z * (z - p) ^ 2 := by
      rw [← e₁]
      linear_combination -(z - p) * e₂
    rw [e, norm_mul, norm_pow, dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (hsub hz).2.2.le (sq_nonneg _)

theorem equicontinuous {x : ℂ} (hx : x ∈ Ω) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ n : ℕ, dist (f^[n] y) (f^[n] x) < ε := by
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (A.op.mem_nhds hx)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp A.bounded
  have hcont : ContinuousAt (fun y => (M + M) / r * dist y x) x :=
    continuousAt_const.mul (continuousAt_id.dist continuousAt_const)
  have hsmall := hcont.eventually (gt_mem_nhds (by simpa using he :
    (M + M) / r * dist x x < ε))
  filter_upwards [hsmall, Metric.ball_mem_nhds x hr0] with y hy hy'
  intro n
  have hm : MapsTo f^[n] (ball x r) (closedBall (f^[n] x) (M + M)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans
      (add_le_add (hM _ (A.self.iterate n (hr hz))) (hM _ (A.self.iterate n hx)))
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((A.iterate_hol n).differentiableOn.mono hr) hm hy').trans_lt hy

omit A in
theorem iterate_bound {b r : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (h : ∀ z ∈ ball p r, dist (f z) p ≤ b * dist z p) {x : ℂ} (hx : x ∈ ball p r)
    (n : ℕ) : f^[n] x ∈ ball p r ∧ dist (f^[n] x) p ≤ b ^ n * dist x p := by
  induction n with
  | zero => exact ⟨hx, by simp⟩
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    have hstep := h _ ih.1
    refine ⟨?_, hstep.trans (mul_le_mul_of_nonneg_left ih.2 hb.le)⟩
    exact hstep.trans_lt ((mul_le_of_le_one_left dist_nonneg hb1.le).trans_lt (mem_ball.mp ih.1))

/-- Openness of entry uses a finite iterate. Relative closedness follows from
equicontinuity of all iterates and convergence for the points that have entered. -/
theorem converges {z : ℂ} (hz : z ∈ Ω) :
    Tendsto (fun n : ℕ => f^[n] z) atTop (𝓝 p) := by
  obtain ⟨r, b, _, hr, hb, _, hb1, _, _, he⟩ := A.local_estimates
  let V := {x | x ∈ Ω ∧ ∃ m : ℕ, f^[m] x ∈ ball p r}
  have hopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, m, hm⟩
    have hc := (A.iterate_hol m x hx).continuousAt
    filter_upwards [A.op.eventually_mem hx, hc.preimage_mem_nhds
      (isOpen_ball.mem_nhds hm)] with y hy hy'
    exact ⟨hy, m, hy'⟩
  have hlim : ∀ x ∈ V, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p) := by
    rintro x ⟨_, m, hm⟩
    apply (tendsto_add_atTop_iff_nat m).mp
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (g := fun n => b ^ n * dist (f^[m] x) p)
      (fun n => ?_) ?_
    · rw [iterate_add_apply]
      exact (iterate_bound hb hb1 (fun y hy => (he _ hy).1) hm n).2
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1).mul_const
        (dist (f^[m] x) p)
  have hcl : closure V ∩ Ω ⊆ V := by
    rintro x ⟨hcx, hx⟩
    obtain ⟨y, hy, hyx⟩ := ((mem_closure_iff_frequently.mp hcx).and_eventually
      (A.equicontinuous hx (half_pos hr))).exists
    obtain ⟨m, hm⟩ := ((hlim y hy).eventually (ball_mem_nhds p (half_pos hr))).exists
    refine ⟨hx, m, ?_⟩
    rw [mem_ball]
    apply (dist_triangle _ (f^[m] y) _).trans_lt
    rw [dist_comm (f^[m] x)]
    exact (add_lt_add (hyx m) (mem_ball.mp hm)).trans_eq (add_halves r)
  have hbase : (Ω ∩ V).Nonempty :=
    ⟨p, A.mem, A.mem, 0, mem_ball_self hr⟩
  exact hlim _ (A.conn.subset_of_closure_inter_subset hopen hbase hcl hz)

end Attracting
end RealMultipliers
