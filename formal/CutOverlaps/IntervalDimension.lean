import CutOverlaps.IntervalResult

/-! The ambient complex analytic extension and the core can
be constructed before the source law is chosen. Neither the
extension nor its conformality is an additional input. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Lift Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I : Set ℝ}

theorem interval_dimension (compact : IsCompact I) (interval : Convex ℝ I)
    (inter : (interior I).Nonempty) (inv : ∀ a, MapsTo (f a) I I)
    (smooth : ∀ a, AnalyticOnNhd ℝ (f a) I)
    (bound : ∀ a, ∀ x ∈ I, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1)
    (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x) :
    ∃ (r : Realized f I Unit) (g : A → ℂ → ℂ) (J : Set ℂ) (q : Realized g J Unit),
      Aligned r q ∧ (∀ p : Process A, q.observation.projectionEntropy p =
        r.observation.projectionEntropy p) ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 1 → Inputs r q p) →
        r.IntervalFormula p ∧ q.Formula p 1 := by
  obtain ⟨r,_,_⟩ := Realized.interval compact interval inter inv smooth
    (fun a x hx => abs_pos.mp (bound a x hx).1) (fun a x hx => (bound a x hx).2)
  obtain ⟨g,t⟩ := Lift.trace smooth
  have c := line_compact compact
  have live := line_live (inter.mono interior_subset)
  have forward := t.forward inv
  have slope := t.derivative bound
  obtain ⟨J,Ω,inside,cJ,vJ,ho,sub,diff,inj,small,shrink,strict⟩ :=
    tube c (line_convex interval) forward t.hol slope (t.pairs interval smooth bound)
  obtain ⟨q,core,_,_,dim⟩ :=
    axis_dimension cJ vJ.isPreconnected ho sub strict shrink small inj diff c.isClosed
      live inside forward (fun x hx => line_real x hx) (t.moves moves)
  have h : Aligned r q := by
    refine ⟨t,inv,inter,inside.trans q.contains,?_,?_⟩
    · rw [core]
      exact vJ.isPreconnected
    rw [core]
    exact fun a => ((diff a).analyticOnNhd ho).mono sub
  obtain ⟨df⟩ := Distortion.analytic r.system compact (r.contains.trans r.system.sub) inv
    smooth (fun a x hx => by rw [Real.norm_eq_abs]; exact (bound a x hx).2)
  obtain ⟨dg⟩ := Distortion.analytic q.system c (h.inside.trans q.system.sub)
    forward t.hol (fun a x hx => (slope a x hx).2)
  refine ⟨r,g,J,q,h,h.entropy df dg,?_⟩
  intro p hp inputs
  have law := dim p hp (fun deficit => (h.identify df dg p).mpr
    (inputs (by rw [←h.ratio df dg]; exact deficit)))
  exact ⟨h.formula df dg p law,law⟩

theorem unit_interval_dimension (inv : ∀ a, MapsTo (f a) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ a, AnalyticOnNhd ℝ (f a) (Icc 0 1))
    (bound : ∀ a, ∀ x ∈ Icc 0 1, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1)
    (moves : ¬ ∃ x ∈ Icc 0 1, ∀ a, f a x = x) :
    ∃ (r : Realized f (Icc 0 1) Unit) (g : A → ℂ → ℂ) (J : Set ℂ) (q : Realized g J Unit),
      Aligned r q ∧ (∀ p : Process A, q.observation.projectionEntropy p =
        r.observation.projectionEntropy p) ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 1 → Inputs r q p) →
        r.IntervalFormula p ∧ q.Formula p 1 :=
  interval_dimension isCompact_Icc (convex_Icc _ _)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one) inv smooth bound moves

end CutOverlaps.Components.Realized
