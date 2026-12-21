import CutOverlaps.DomainResult
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.RealDeriv

/-! The coefficients of a real germ give a complex power
series on the same disk, agreeing with the original function
at every real point of that disk. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Lift
open FormalMultilinearSeries

def series (p : FormalMultilinearSeries ℝ ℝ ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun n => (p.coeff n : ℂ))

theorem series_norm (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) :
    ‖series p n‖ = ‖p n‖ := by
  rw [series, ofScalars_norm, Complex.norm_real, norm_apply_eq_norm_coef]

theorem radius (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    (series p).radius = p.radius :=
  le_antisymm (radius_le_of_le (fun n => (series_norm p n).ge))
    (radius_le_of_le (fun n => (series_norm p n).le))

theorem real_term (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) (x y : ℝ) :
    series p n (fun _ => (y:ℂ) - x) = (p n (fun _ => y - x) : ℂ) := by
  simp only [series, apply_eq_pow_smul_coeff, coeff_ofScalars, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub]

theorem local_disk {f : ℝ → ℝ} {x : ℝ} (h : AnalyticAt ℝ f x) :
    ∃ (r : ℝ) (g : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ g (ball (x:ℂ) r) ∧
      ∀ y : ℝ, (y:ℂ) ∈ ball (x:ℂ) r → g y = (f y:ℂ) := by
  obtain ⟨p,R,hp⟩ := h
  let g := fun z : ℂ => (series p).sum (z - x)
  have hg : HasFPowerSeriesOnBall g (series p) (x:ℂ) R := by
    refine ⟨by rw [radius]; exact hp.r_le, hp.r_pos, ?_⟩
    intro y hy
    have hmem : y ∈ eball (0:ℂ) (series p).radius := by
      rw [radius]
      exact eball_subset_eball hp.r_le hy
    simpa only [g,add_sub_cancel_left] using (series p).hasSum hmem
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (eball_mem_nhds (x:ℂ) hp.r_pos)
  refine ⟨r,g,hr,hg.analyticOnNhd.mono sub,?_⟩
  intro y hy
  have he := sub hy
  have hm : y ∈ eball x R := by
    rw [mem_eball] at he ⊢
    rwa [Complex.isometry_ofReal.edist_eq] at he
  refine (hg.hasSum_sub he).unique ?_
  simpa only [real_term] using Complex.hasSum_ofReal.mpr (hp.hasSum_sub hm)

end CutOverlaps.Lift
