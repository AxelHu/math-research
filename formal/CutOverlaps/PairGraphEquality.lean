import CutOverlaps.PairGraphHeight
import CutOverlaps.PairLiftIn

/-! Exact entropy on a complex core, or on a real interval, when
the generators satisfy algebraic graph equations in an analytic
coordinate. Equations are needed only on a set accumulating at
one point. -/

noncomputable section
open Set Filter Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Growth.Charted
open Components Geometric Phase AnalyticOverlaps.Field

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → ℂ → ℂ} {I J Ω : Set ℂ}
    {H : ℂ → ℂ} [CompactSpace I] {r : RegularSystem g I J}
    {s : Presentation r.inner K} {f : Angles.Readout ℂ K} {p : Process A}

theorem graph_equality (h : Coordinate Ω H) (sub : J ⊆ Ω)
    (seed : Elimination.Seed (fun a => rechart Ω H (g a)) (H '' I)) (hp : p.Positive)
    (conn : IsPreconnected I) (moves : Avoid.Moving r.inner)
    (standard : Distortion.Standard f s) (thin : s.ratio p < Fintype.card K)
    (sampling : FiniteAngles p s f) : rateOf r.inner p = s.projectionEntropy p := by
  have live : I.Nonempty := ⟨_,(s.point (Classical.arbitrary _)).property⟩
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace I)
  obtain ⟨U,op,inside,eq,diff⟩ := graph_domain r h sub conn seed
  obtain ⟨V,a,v,inc,spread⟩ := exterior r h sub compact conn live op inside
  letI : CompactSpace V := isCompact_iff_compactSpace.mp v.compact
  have growth := graph_growth r h sub live eq diff v inc spread
  have low := (new_ratio (r := r) (s := s) (p := p) v).trans_lt thin
  have active : Avoid.Moving v.inner := moves
  have std : Distortion.Standard (r := v) f s := new_standard (r := r) (s := s) v standard
  have exp := new_experiment (r := r) (s := s) v sampling
  have result := HeightGrowth.equality (r := v) (s := s) (f := f) (p := p)
    growth hp conn active std low exp
  exact result.trans (new_entropy (r := r) (s := s) (p := p) v)

end CutOverlaps.Growth.Charted

namespace CutOverlaps.Lift.Enclosure
open Components Geometric Angles AnalyticOverlaps.Field

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I : Set ℝ} {r : Realized f I Unit}
    (e : Enclosure r) {g : A → ℂ → ℂ} (T : Trace f g r.core)

include e T

theorem graph_equality {Ω : Set ℂ} {H : ℂ → ℂ} (h : Coordinate Ω H)
    (sub : line r.core ⊆ Ω)
    (seed : Elimination.Seed (fun a => rechart Ω H (g a)) (H '' (line r.core)))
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
  obtain ⟨z,hz,rest⟩ := seed
  have bigger : Elimination.Seed (fun a => rechart Ω H (g a)) (H '' q.core) :=
    ⟨z,image_mono comparison.contains hz,rest⟩
  have eq := Growth.Charted.graph_equality (r := q.system) h ext bigger hp t.connected moving (Distortion.standard_line _)
    deficit ((t.angles p).mpr sampling)
  rwa [t.rate,t.entropy df dg] at eq

end CutOverlaps.Lift.Enclosure
