import CutOverlaps.PairLiftIn
import CutOverlaps.PairChartGrowth
import CutOverlaps.GrowthRestrict

/-! Exact product entropy for a projective coordinate. The entropy
experiment is kept in the original variable. Only the growth test
temporarily uses the other coordinate. -/

noncomputable section
open Set Filter Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Lift.Enclosure
open Components Geometric Angles AnalyticOverlaps.Field

attribute [local instance] Realized.outer_compact

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I : Set ℝ} {r : Realized f I Unit}
    (e : Enclosure r) {g : A → ℂ → ℂ} (T : Trace f g r.core)

include e T

theorem rechart_equality {Ω : Set ℂ} {H : ℂ → ℂ} (h : Coordinate Ω H)
    (sub : line r.core ⊆ Ω)
    (letters : Growth.Quotients (fun a => rechart Ω H (g a)) (H '' Ω))
    (compact : IsCompact I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x)
    (p : Process A) (hp : p.Positive) (thin : r.observation.ratio p < 1)
    (sampling : FiniteAngles p r.observation (modulus ℝ)) :
    rateOf r.system.inner p = r.observation.projectionEntropy p := by
  obtain ⟨J,q,comparison,ext⟩ := e.compare_in T h.domain sub inter inv
  have t := comparison.toAligned
  have c := line_compact compact
  have forward := t.trace.forward inv
  have slope := t.trace.derivative e.slope
  have small := fun a x hx => (slope a x hx).2
  obtain ⟨df⟩ := Distortion.analytic r.system compact (r.contains.trans r.system.sub)
    inv e.analytic (fun a x hx => by rw [Real.norm_eq_abs]; exact (e.slope a x hx).2)
  obtain ⟨dg⟩ := Distortion.analytic q.system c (t.inside.trans q.system.sub)
    forward t.trace.hol small
  have deficit : q.observation.ratio p < Fintype.card Unit := by
    rw [t.ratio df dg,Fintype.card_unit,Nat.cast_one]
    exact thin
  have moving : Avoid.Moving q.system.inner := by
    rintro ⟨z,fix⟩
    let w := Classical.arbitrary (Path A)
    have mem : (z:ℂ) ∈ line I := by
      rw [←q.observation.pinned q.system.shrinking fix w,t.point]
      exact ⟨_,r.coded w,rfl⟩
    exact t.trace.moves moves ⟨z,mem,fun a => congrArg Subtype.val (fix a)⟩
  have live := (line_live (inter.mono interior_subset)).mono t.inside
  have growth := Growth.Charted.height_growth q.system h ext live
    (letters.mono (image_mono ext))
  have eq := growth.equality hp t.connected moving (Distortion.standard_line _)
    deficit ((t.angles p).mpr sampling)
  rwa [t.rate,t.entropy df dg] at eq

open Polynomial in
theorem chart_equality (proj : SimultaneouslyProjective (line r.core) g)
    (compact : IsCompact I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x)
    (p : Process A) (hp : p.Positive) (thin : r.observation.ratio p < 1)
    (sampling : FiniteAngles p r.observation (modulus ℝ)) :
    rateOf r.system.inner p = r.observation.projectionEntropy p := by
  obtain ⟨s,pos,H,h,_,mobius⟩ := proj
  refine e.rechart_equality T h (self_subset_thickening pos _) ?_
    compact inter inv moves p hp thin sampling
  intro i
  obtain ⟨a,b,c,d,_,formula⟩ := mobius i
  refine ⟨C (a:ℂ)*X+C (b:ℂ),C (c:ℂ)*X+C (d:ℂ),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  simp only [eval_add,eval_mul,eval_C,eval_X,h.rechart_at _ hx]
  exact formula x hx

end CutOverlaps.Lift.Enclosure
