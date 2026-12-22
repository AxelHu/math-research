import CutOverlaps.LineChart
import CutOverlaps.RealSlice
import AnalyticOverlaps.FieldSystemTubes

/-!
Restrict the holomorphic Koenigs coordinate from AnalyticOverlaps
to the original interval. The generator may reverse orientation and
its fixed point may be an endpoint.
-/

noncomputable section
open Set Filter Topology Function Metric

namespace CutOverlaps.Line

structure Linearizer (g : ℝ → ℝ) (c : ℝ) where
  h : ℝ → ℝ
  analytic : AnalyticOnNhd ℝ h segment
  regular : ∀ x ∈ segment, deriv h x ≠ 0
  center : h c = 0
  C : ℝ
  pos : 0 < C
  upper : ∀ {x y}, x ∈ segment → y ∈ segment → dist (h x) (h y) ≤ C * dist x y
  lower : ∀ {x y}, x ∈ segment → y ∈ segment → dist x y ≤ C * dist (h x) (h y)
  linearizes : ∀ x ∈ segment, h (g x) = deriv g c * h x
  rule : ∀ x ∈ segment, deriv h (g x) * deriv g x = deriv g c * deriv h x

open AnalyticOverlaps.Field

theorem Interval.linearizer {A : Type*} {f : A → ℝ → ℝ} (sys : Interval f)
    (i : A) {c : ℝ} (hc : c ∈ segment) (fixed : f i c = c) :
    Nonempty (Linearizer (f i) c) := by
  obtain ⟨F,tr⟩ := Lift.trace sys.analytic
  have branch : IntervalBranch 0 1 (F i) :=
    ⟨tr.hol i,tr.forward sys.forward i,fun z hz => (tr.derivative sys.slope i z hz).1,
      fun z hz => (tr.derivative sys.slope i z hz).2⟩
  obtain ⟨s,hs,good⟩ := branch.tubes zero_lt_one
  have tube := good s hs le_rfl
  obtain ⟨b,a,ρ,hb,ha,ha',attr⟩ := branch.attractor zero_lt_one hs tube
  have hb' : b ∈ segment := by
    obtain ⟨x,hx,h⟩ := hb
    rwa [← Complex.ofReal_injective h]
  have same : b = c := by
    have fb := Complex.ofReal_injective ((tr.eq i b hb').symm.trans attr.fixed)
    by_contra ne
    have less := (tr.pairs (convex_Icc 0 1) sys.analytic sys.slope i b
      (realInterval.ofReal_mem hb') c (realInterval.ofReal_mem hc)
      (Complex.ofReal_injective.ne ne)).2
    rw [tr.eq i b hb',tr.eq i c hc,fb,fixed] at less
    exact lt_irrefl _ less
  subst b
  have eq : deriv (f i) c = a :=
    Complex.ofReal_injective ((tr.slope i c hc).symm.trans attr.multiplier)
  subst a
  let H := koenigs (F i) c (Complex.ofReal (deriv (f i) c))
  have card := attr.coordinate ((realInterval.convex 0 1).thickening s).isPreconnected
    (realInterval.symmetric 0 1 s) tube.real tube.injective tube.noncritical
  have sub := self_subset_thickening hs (realInterval 0 1)
  have incl {x : ℝ} (hx : x ∈ segment) := sub (realInterval.ofReal_mem hx)
  let h (x : ℝ) := (H x).re
  have smooth : AnalyticOnNhd ℝ h segment := by
    intro x hx
    have aH : AnalyticAt ℝ H (x:ℂ) :=
      @AnalyticAt.restrictScalars ℝ _ ℂ ℂ _ _ _ _ ℂ _ _ _
        (by exact IsScalarTower.right) _ (by exact IsScalarTower.right) H x
        (card.analytic _ (incl hx))
    exact (Complex.reCLM.analyticAt _).comp (aH.comp (Complex.ofRealCLM.analyticAt x))
  have val {x : ℝ} (hx : x ∈ segment) : (h x : ℂ) = H x :=
    Complex.ext rfl ((Complex.ofReal_im _).trans (card.real x (incl hx)).symm)
  have ds {x : ℝ} (hx : x ∈ segment) : Complex.ofReal (deriv h x) = deriv H (x:ℂ) := by
    have D := (card.analytic _ (incl hx)).differentiableAt.hasDerivAt
    have same : deriv h x = (deriv H (x:ℂ)).re := D.real_of_complex.deriv
    rw [same]
    exact Complex.ext rfl ((Complex.ofReal_im _).trans
      (card.real.deriv card.domain card.analytic x (incl hx)).symm)
  have nz (x : ℝ) (hx : x ∈ segment) : deriv h x ≠ 0 := by
    intro hz
    apply card.regular _ (incl hx)
    rw [← ds hx,hz,Complex.ofReal_zero]
  obtain ⟨u,pu,hi⟩ := compact_upper (realInterval.compact 0 1) (card.analytic.mono sub)
  obtain ⟨d,pd,lo⟩ := compact_lower (realInterval.compact 0 1) ⟨c,hb⟩
    (card.analytic.mono sub) (card.injective.mono sub) (fun _ hz => card.regular _ (sub hz))
  let C := max u d⁻¹
  have length {x y : ℝ} (hx : x ∈ segment) (hy : y ∈ segment) :
      ‖H x - H y‖ = dist (h x) (h y) := by
    rw [← val hx,← val hy,← dist_eq_norm,Complex.isometry_ofReal.dist_eq]
  refine ⟨⟨h,smooth,nz,?_,C,pu.trans_le (le_max_left _ _),?_,?_,?_,?_⟩⟩
  · apply Complex.ofReal_injective
    rw [val hc,Complex.ofReal_zero]
    exact attr.coordinate_center
  · intro x y hx hy
    have up := hi _ (realInterval.ofReal_mem hy) _ (realInterval.ofReal_mem hx)
    rw [length hx hy,← dist_eq_norm,Complex.isometry_ofReal.dist_eq] at up
    exact up.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · intro x y hx hy
    have low := lo _ (realInterval.ofReal_mem hx) _ (realInterval.ofReal_mem hy)
    rw [length hx hy,← dist_eq_norm,Complex.isometry_ofReal.dist_eq] at low
    exact ((le_inv_mul_iff₀ pd).mpr low).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro x hx
    apply Complex.ofReal_injective
    rw [val (sys.forward i hx),← tr.eq i x hx,Complex.ofReal_mul,val hx]
    exact attr.linearizes (incl hx)
  · intro x hx
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_mul,ds (sys.forward i hx),ds hx,
      ← tr.eq i x hx,← tr.slope i x hx]
    exact attr.derivative_rule (incl hx)

end CutOverlaps.Line
