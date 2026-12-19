import PeakCoeff.Link.AmbientStep

/-! The original definition in the ambient space is recovered exactly.
Divergence of the initial frequencies is deduced, and the limiting
vector is not assumed to belong to the reduced subspace. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def ambientPeaks (F : V → ℂ) (θ : ℝ) (U : V →L[ℝ] V) : Set V :=
  {v | v ≠ 0 ∧ ∃ (x : ℕ → V) (N : ℕ → ℕ), Tendsto N atTop atTop ∧
    Tendsto (fun n => ‖F (x n)‖) atTop (𝓝 θ) ∧
    Tendsto (fun n => (U^(N n)) (x n)) atTop (𝓝 v)}

namespace Presentation
variable {T : PeakSystem I V} (P : Presentation T G) {U : V →L[ℝ] V}

theorem blowup (hU : P.Step U) {v : V} (hv : v ≠ 0)
    {x : ℕ → V} {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (ht : Tendsto (fun n => (U^(N n)) (x n)) atTop (𝓝 v)) :
    Tendsto (fun n => ‖x n‖) atTop atTop := by
  have hs : Tendsto (fun n => P.S.scale (P.step^(N n))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(P.small P.step_large).comp hn,
      Eventually.of_forall (fun _ => P.S.pos _)⟩
  have hp := norm_pos_iff.mpr hv
  refine tendsto_atTop_mono' _ ?_ (hs.inv_tendsto_nhdsGT_zero.atTop_mul_const (half_pos hp))
  filter_upwards [ht.norm.eventually_const_lt (half_lt_self hp)] with n he
  rw [P.pow_norm hU] at he
  exact (inv_mul_le_iff₀ (P.S.pos _)).mpr he.le

theorem ambient_mem (hU : P.Step U) {v : V}
    {x : ℕ → V} (hx : T.Extremal x) {N : ℕ → ℕ}
    (ht : Tendsto (fun n => (U^(N n)) (x n)) atTop (𝓝 v)) :
    v ∈ peakSpace T := by
  let W := peakSpace T
  have he : Tendsto (fun n => (U^(N n)) (x n)-(U^(N n)) (W.starProjection (x n)))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := ht.norm.mul (transverse_vanish T hx)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hx.1.eventually (eventually_gt_atTop 0)] with n hn
    rw [← map_sub,P.pow_norm hU,P.pow_norm hU,mul_assoc,mul_div_cancel₀ _ hn.ne']
  have hlim : Tendsto (fun n => (U^(N n)) (W.starProjection (x n))) atTop (𝓝 v) := by
    simpa only [sub_sub_cancel,sub_zero] using ht.sub he
  apply W.closed_of_finiteDimensional.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  rw [Submodule.starProjection_apply,P.pow_agrees hU]
  exact Subtype.property _

theorem ambient_iff (hU : P.Step U) {v : V} :
    v ∈ ambientPeaks T.F T.θ U ↔ ∃ u, P.Peak u ∧ (u:V)=v := by
  constructor
  · rintro ⟨hv,x,N,hn,hF,ht⟩
    have hx : T.Extremal x := ⟨P.blowup hU hv hn ht,hF⟩
    let u : peakSpace T := ⟨v,P.ambient_mem hU hx ht⟩
    have hu : u≠0 := fun e => hv (congrArg Subtype.val e)
    exact ⟨u,(P.peak_characterization hU u).mpr ⟨hu,x,N,hx,hn,ht⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨hne,x,N,hx,hn,ht⟩ := (P.peak_characterization hU u).mp hu
    exact ⟨fun e => hne (Subtype.ext e),x,N,hn,hx.2,ht⟩

theorem ambient_finite (hU : P.Step U) {l : ℝ} (hl : 0<l) (b : ℝ) :
    {v ∈ ambientPeaks T.F T.θ U | l ≤ ‖v‖ ∧ ‖v‖ ≤ b}.Finite := by
  apply ((P.finite_annulus hl b).image (fun u : peakSpace T => (u:V))).subset
  rintro v ⟨hv,hs⟩
  obtain ⟨u,hu,rfl⟩ := (P.ambient_iff hU).mp hv
  exact ⟨u,⟨hu,hs⟩,rfl⟩

end Presentation
end PeakLink
