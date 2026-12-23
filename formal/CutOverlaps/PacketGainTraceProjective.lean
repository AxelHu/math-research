import CutOverlaps.PacketGainTraceLower
import CutOverlaps.HistoryMarkerReal

/-! The exceptional coordinate supplied by the complex dichotomy
restricts to the very same projective exception used in the real
marker theorem. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

open Line

omit [Fintype σ] [Nonempty σ] in
theorem projective (T : Lift.Trace G.map φ Line.segment)
    (yes : SimultaneouslyProjective (Lift.line Line.segment) φ) :
    History.Markers.Projective G.map := by
  obtain ⟨s,pos,H,card,_,mobius⟩ := yes
  have incl {x : ℝ} (hx : x ∈ Line.segment) : (x:ℂ) ∈ thickening s (Lift.line Line.segment) :=
    self_subset_thickening pos _ ⟨_,hx,rfl⟩
  let h (x : ℝ) := (H x).re
  have smooth : AnalyticOnNhd ℝ h Line.segment := by
    intro x hx
    have aH : AnalyticAt ℝ H (x:ℂ) :=
      @AnalyticAt.restrictScalars ℝ _ ℂ ℂ _ _ _ _ ℂ _ _ _
        (by exact IsScalarTower.right) _ (by exact IsScalarTower.right) H x
        (card.analytic _ (incl hx))
    exact (Complex.reCLM.analyticAt _).comp (aH.comp (Complex.ofRealCLM.analyticAt x))
  have val {x : ℝ} (hx : x ∈ Line.segment) : (h x : ℂ) = H x :=
    Complex.ext rfl ((Complex.ofReal_im _).trans (card.real x (incl hx)).symm)
  have ds {x : ℝ} (hx : x ∈ Line.segment) : Complex.ofReal (deriv h x) = deriv H (x:ℂ) := by
    have D := (card.analytic _ (incl hx)).differentiableAt.hasDerivAt
    have same : deriv h x = (deriv H (x:ℂ)).re := D.real_of_complex.deriv
    rw [same]
    exact Complex.ext rfl ((Complex.ofReal_im _).trans
      (card.real.deriv card.domain card.analytic x (incl hx)).symm)
  have nz (x : ℝ) (hx : x ∈ Line.segment) : deriv h x ≠ 0 := by
    intro hz
    apply card.regular _ (incl hx)
    rw [← ds hx,hz,Complex.ofReal_zero]
  refine ⟨h,smooth,nz,?_⟩
  intro j
  obtain ⟨a,b,c,d,det,rule⟩ := mobius j
  refine ⟨a,b,c,d,det,?_⟩
  intro x hx
  obtain ⟨den,eq⟩ := rule _ (incl hx)
  constructor
  · intro zero
    apply den
    rw [←val hx,←Complex.ofReal_mul,←Complex.ofReal_add,zero,Complex.ofReal_zero]
  apply Complex.ofReal_injective
  rw [val (G.mapsTo j hx),← T.eq j x hx,eq,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,val hx]

end DistinctPressure.PacketGain.Guarding
