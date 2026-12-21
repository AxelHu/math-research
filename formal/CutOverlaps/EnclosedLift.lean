import CutOverlaps.RealEnclosure
import CutOverlaps.ConditionalSections

/-! Lift a given real enclosure, including its entire
comparison interval, before the probability law is specified. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift.Enclosure
open Components Angles Geometric

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I : Set ℝ} {r : Realized f I Unit}
    (e : Enclosure r)

include e

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem analytic : ∀ a, AnalyticOnNhd ℝ (f a) I :=
  fun a x hx => (e.smooth x (r.system.sub (r.contains hx)) a).1

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem slope : ∀ a, ∀ x ∈ I, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1 :=
  fun a x hx => (e.smooth x (r.system.sub (r.contains hx)) a).2

theorem compare (inter : (interior I).Nonempty) (inv : ∀ a, MapsTo (f a) I I) :
    ∃ (g : A → ℂ → ℂ) (J : Set ℂ) (q : Realized g J Unit), Comparison r q := by
  have c := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  have live := (inter.mono interior_subset).mono r.contains
  have smooth (a) : AnalyticOnNhd ℝ (f a) r.core :=
    fun x hx => (e.smooth x (r.system.sub hx) a).1
  have bound (a) (x) (hx : x ∈ r.core) := (e.smooth x (r.system.sub hx) a).2
  have invK (a : A) : MapsTo (f a) r.core r.core :=
    fun _ hx => r.system.forward a (r.system.sub hx)
  obtain ⟨g,t⟩ := Lift.trace smooth
  have forward := t.forward invK
  obtain ⟨J,Ω,inside,cJ,vJ,ho,sub,diff,inj,small,shrink,strict⟩ :=
    tube (line_compact c) (line_convex e.inner) forward t.hol (t.derivative bound)
      (t.pairs e.inner smooth bound)
  obtain ⟨q,core,_,_⟩ :=
    Realized.axis cJ ho sub strict shrink small inj diff (line_compact c).isClosed
      (line_live live) inside forward (fun x hx => line_real x hx)
  have traceI : Trace f g I := ⟨fun a => (t.hol a).mono (image_mono r.contains),
    fun a _ h => t.eq a _ (r.contains h),fun a _ h => t.slope a _ (r.contains h)⟩
  have inK := inside.trans q.contains
  refine ⟨g,J,q,⟨traceI,inv,inter,(image_mono r.contains).trans inK,?_,?_⟩,t,inK⟩
  · rw [core]
    exact vJ.isPreconnected
  rw [core]
  exact fun a => ((diff a).analyticOnNhd ho).mono sub

theorem comparison (compact : IsCompact I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x)
    (p : Process A) (hp : p.Positive) (thin : r.observation.ratio p < 1)
    (sampling : FiniteAngles p r.observation (modulus ℝ))
    {S : ℝ} (reports : IntervalReports f I p S) :
    ExpReports r.system.inner p S ∧ (r.Closing → rateOf r.system.inner p ≤ S) := by
  obtain ⟨g,J,q,h⟩ := e.compare inter inv
  have t := h.toAligned
  have c := line_compact compact
  have live := line_live (inter.mono interior_subset)
  have forward := t.trace.forward inv
  have slope := t.trace.derivative e.slope
  have small := fun a x hx => (slope a x hx).2
  obtain ⟨df⟩ := Distortion.analytic r.system compact (r.contains.trans r.system.sub)
    inv e.analytic (fun a x hx => by rw [Real.norm_eq_abs]; exact (e.slope a x hx).2)
  obtain ⟨dg⟩ := Distortion.analytic q.system c (t.inside.trans q.system.sub)
    forward t.trace.hol small
  obtain ⟨θ,good⟩ := q.observation.coding.phase p.law
  have deficit : q.observation.ratio p < Fintype.card Unit := by
    rw [t.ratio df dg,Fintype.card_unit,Nat.cast_one]
    exact thin
  have tests := q.holomorphic_tests (modulus ℂ) (Distortion.standard_line _) p hp
    c live t.inside t.connected forward t.trace.hol small (t.trace.moves moves)
    deficit ((t.angles p).mpr sampling) θ
  exact h.from_tests hp good tests reports

end CutOverlaps.Lift.Enclosure
