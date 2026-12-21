import LocalPollard.PhaseFoldCompression
import LocalPollard.PeriodicScoreEnvelope

/-! Real inputs reduce to the centered finite model, with no periodicity imposed on either input. -/

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.PhaseFold

open Arc PeriodicScore

variable {P Q T U V : ℝ → ℝ} {n : ℕ} {r θ : ℝ}

private theorem four_circles (hp : Profile P) (hq : Profile Q) (hu : Profile U)
    (hv : Profile V) (ht : Profile T) (ft : Function.Periodic T 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    splitCost θ r (mean P) (mean U) (mean Q) (mean V) (mean T) ≤
      (1-θ*r)*((1-θ*r)*cost P Q T + r*cost P V T) +
      r*((1-θ*r)*cost U Q T + r*cost U V T) := by
  have hw : 0 ≤ 1-θ*r :=
    sub_nonneg.mpr ((mul_le_of_le_one_left hr.1 hθ.2).trans hr.2)
  have row_lower : ∀ A, Profile A →
      (1-θ*r)*arcCost (mean A) (mean Q) (mean T) + r*arcCost (mean A) (mean V) (mean T) ≤
      (1-θ*r)*cost A Q T + r*cost A V T := by
    intro A hA
    exact add_le_add (mul_le_mul_of_nonneg_left (circle hA hq ht ft) hw)
      (mul_le_mul_of_nonneg_left (circle hA hv ht ft) hr.1)
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left (row_lower P hp) hw)
    (mul_le_mul_of_nonneg_left (row_lower U hu) hr.1))
  unfold splitCost rowCost
  ring

theorem reduce (hp : Band P) (hq : Band Q) (ht : Profile T)
    (ft : Function.Periodic T r) (hn : 0 < (n : ℝ))
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (he : (n+θ)*r = 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      foldedMass θ r u = mass P ∧ foldedMass θ r v = mass Q ∧
      layerCost θ r u v (mean (phase T r)) ≤ triple P Q T := by
  have hb := bulk_profile (r := r) hp.toProfile hn
  have hc := bulk_profile (r := r) hq.toProfile hn
  have hx := extra_profile (n := n) (r := r) (θ := θ) hp.toProfile
  have hy := extra_profile (n := n) (r := r) (θ := θ) hq.toProfile
  have ha := phase_profile (r := r) ht
  obtain ⟨u,hu,v,hv,h₁,h₂,h₃⟩ :=
    compress hθ hr (mean_mem hb) ⟨(mean_mem hx).1,mean_extra_le hp.toProfile hθ⟩
      (mean_mem hc) ⟨(mean_mem hy).1,mean_extra_le hq.toProfile hθ⟩ (mean_mem ha)
  refine ⟨u,hu,v,hv,h₁.trans (mass_split hp hθ he).symm,
    h₂.trans (mass_split hq hθ he).symm, h₃.trans ?_⟩
  rw [cost_split hp hq ht ft hn hθ he]
  exact four_circles hb hc hx hy ha (phase_periodic ft) hθ hr

theorem block_eq (T : ℝ → ℝ) (r : ℝ) : block T 0 r = r * mean (phase T r) := by
  unfold block mean phase
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left]
  simp

end LocalPollard.PhaseFold
