import LocalPollard.LocalLimit
import LocalPollard.Average

open MeasureTheory Set Topology
open Filter hiding join
open scoped ENNReal
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

theorem reflected_null_transfer {P : ℝ → Prop} (h : ∀ᵐ y : ℝ, P y) :
    ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), P (2*z.2-z.1) := by
  obtain ⟨S,hs,hS,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hg : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), 2*z.2-z.1 ∈ Sᶜ := by
    have hmeas : MeasurableSet {z : ℝ × ℝ | 2*z.2-z.1 ∈ Sᶜ} :=
      hS.compl.preimage ((measurable_const.mul measurable_snd).sub measurable_fst)
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    apply ae_of_all
    intro x
    have hn : ∀ᵐ y : ℝ, y ∈ Sᶜ := by simpa [ae_iff] using hnull
    have ht := (quasiMeasurePreserving_add_right volume (-x)).ae hn
    simpa only [sub_eq_add_neg] using scale_ae ht (show (2 : ℝ) ≠ 0 by norm_num)
  filter_upwards [hg] with z hz
  by_contra hbad
  exact hz (hs hbad)

namespace Marginals
variable {A B m : ℝ → ℝ} (s : Marginals A B m)

theorem ae_below :
    ∀ᵐ z : ℝ × ℝ ∂((volume.prod volume).restrict tri),
      ENNReal.ofReal (chargeAt A B m z) ≤
        liminf (fun k => liminf (fun n => s.interaction k n z) atTop) atTop := by
  apply (ae_restrict_iff' measurableSet_tri).mpr
  have hx := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae
    (s.ga.deriv zero_le_two)
  have hy := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae
    (s.gm.deriv zero_le_two)
  have hz := reflected_null_transfer (s.gb.deriv zero_le_two)
  filter_upwards [hx,hy,hz] with z h₁ h₂ h₃
  intro ht
  rcases z with ⟨x,y⟩
  obtain ⟨hu,hv,hw⟩ := ht
  simp only at hu hv hw h₁ h₂ h₃
  exact s.at_regular hu hv hw (h₁ ⟨hu.le,by linarith⟩)
    (h₃ ⟨by linarith,by linarith⟩) (h₂ ⟨by linarith,by linarith⟩)

theorem measurable_interaction (k n : ℕ) : Measurable (s.interaction k n) :=
  (avg_meas (s.ha n) (s.hb n) (s.he n) (cut_pos k)).ennreal_ofReal

/-- Sharp lower cost integrated over the whole triangle. Marginal
primitives alone converge. No small-loss hypothesis enters here. -/
theorem sharp_lower :
    (∫⁻ z in tri, ENNReal.ofReal (chargeAt A B m z) ∂volume.prod volume) ≤
      liminf (fun n => ENNReal.ofReal (losses (s.a n) (s.b n) (s.e n))) atTop := by
  let μ := (volume.prod volume).restrict tri
  let w : ℕ → ℝ × ℝ → ℝ≥0∞ :=
    fun k z => liminf (fun n => s.interaction k n z) atTop
  have hw (k : ℕ) : Measurable (w k) := Measurable.liminf (s.measurable_interaction k)
  have hu (k : ℕ) : (∫⁻ z, w k z ∂μ) ≤
      liminf (fun n => ENNReal.ofReal (losses (s.a n) (s.b n) (s.e n))) atTop := by
    apply (lintegral_liminf_le (μ := μ) (s.measurable_interaction k)).trans
    exact liminf_le_liminf (Eventually.of_forall fun n =>
      avg_le (s.ha n) (s.hb n) (s.he n) (cut_pos k))
  refine (lintegral_mono_ae s.ae_below).trans
    ((lintegral_liminf_le (μ := μ) hw).trans ?_)
  exact liminf_le_of_le (h := by
    intro c hc
    obtain ⟨k,hk⟩ := hc.exists
    exact hk.trans (hu k))

end Marginals

end LocalPollard
