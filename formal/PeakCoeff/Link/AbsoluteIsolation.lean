import PeakCoeff.Link.PeakPacking
import PeakCoeff.Link.StrictModulus

/-! Relative coincidence of two extremizers implies absolute
coincidence. This argument does not use any exponential rate of
convergence of the phases. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem bounded_isolation (T : PeakSystem I V)
    {x y : ℕ → V} (hx : T.Extremal x) (hy : T.Extremal y)
    (hd : ∀ᶠ n in atTop, ‖x n-y n‖ < 1) :
    Tendsto (fun n => ‖x n-y n‖) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall (fun n => h.trans_le (norm_nonneg _)),fun a ha => ?_⟩
  obtain ⟨q,hq,hgap⟩ := gap_away T ha
  let ε := T.θ*(1-q)/4
  have hε : 0<ε := div_pos (mul_pos T.θ_pos (sub_pos.mpr hq)) (by norm_num)
  obtain ⟨R,δ,hδ,H⟩ := T.bounded_correlation 1 hε
  filter_upwards [hd,hx.1.eventually (eventually_ge_atTop R),
    (tendsto_order.mp hx.2).1 _ (sub_lt_self _ hδ),
    hx.2.eventually_lt_const (lt_add_of_pos_right _ hε),
    (tendsto_order.mp hy.2).1 _ (sub_lt_self _ hε)] with n hn hr hl hu hv
  by_contra! ha'
  rw [norm_sub_rev] at hn ha'
  have hc := H _ hr hl.le (y n-x n) hn.le
  rw [PeakSystem.correlation,add_sub_cancel] at hc
  have hm := norm_le_norm_sub_add (T.F (y n)) (T.F (x n)*T.F (y n-x n))
  rw [norm_mul] at hm
  have hf : ‖T.F (x n)‖*‖T.F (y n-x n)‖ ≤ T.θ*q+ε := by
    refine (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hgap _ ha') T.θ_pos.le)
      (mul_le_of_le_one_right hε.le (T.bounded _))
  have he : 4*ε=T.θ*(1-q) := by unfold ε; ring
  linarith only [hc,hm,hf,hv,he,hε]

theorem relative_to_absolute (T : PeakSystem I V)
    {x y : ℕ → V} (hx : T.Extremal x) (hy : T.Extremal y)
    (hd : ∀ B : ℝ, 0<B → ∀ᶠ n in atTop, B*‖x n-y n‖ ≤ ‖x n‖) :
    Tendsto (fun n => ‖x n-y n‖) atTop (𝓝 0) := by
  apply bounded_isolation T hx hy
  obtain ⟨B,η,hB,hη,h⟩ := T.relative_exclusion
  filter_upwards [hd B hB,(hx.2.add hy.2).eventually (lt_mem_nhds
    (sub_lt_self _ hη))] with n hn hl
  exact lt_of_not_ge (fun h' => (h _ _ h' hn).not_ge hl.le)

namespace Presentation
variable {T : PeakSystem I V} (P : Presentation T G)

theorem absolute {v : peakSpace T} (hv : v≠0)
    {x : ℕ → V} (hx : T.Extremal x)
    {a : ℕ → G} (ha : Tendsto (fun j => P.C.time (a j)) atTop atTop)
    (he : Tendsto (fun j => P.S.scale (a j)*‖x j-P.center (a j) v‖) atTop (𝓝 0)) :
    Tendsto (fun j => ‖x j-P.center (a j) v‖) atTop (𝓝 0) := by
  have hv' : P.Peak v := ⟨hv,x,a,hx,ha,he⟩
  have hy := P.universal_peak hv' ha
  have h := relative_to_absolute T hy hx (by
    intro B _
    have hb := he.const_mul B
    rw [mul_zero] at hb
    filter_upwards [hb.eventually_lt_const (norm_pos_iff.mpr hv)] with n hn
    rw [norm_sub_rev,P.norm_center,le_inv_mul_iff₀ (P.S.pos _),mul_left_comm]
    exact hn.le)
  simpa only [norm_sub_rev (P.center _ _) (x _)] using h

end Presentation
end PeakLink
