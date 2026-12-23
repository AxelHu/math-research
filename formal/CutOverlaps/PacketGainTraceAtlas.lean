import CutOverlaps.PacketGainTraceProjective

/-! Common bounded domains for all guards. The source of the
lower information bound is the nonprojective branch of the
interval dichotomy, tested on the entire real segment. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

structure Atlas (G : Generators σ) where
  φ : σ → ℂ → ℂ
  Ω : Set ℂ
  Δ : Set ℂ
  U : Set ℂ
  V : Set ℂ
  trace : Lift.Trace G.map φ unitInterval
  eye : Lift.line unitInterval ⊆ Ω
  domain : Neighborhood Ω Δ φ
  conn : IsPreconnected Ω
  embed : Δ ⊆ U
  compact : IsCompact U
  linked : IsPreconnected U
  system : RegularSystem φ U V
  charges : Charges Ω (Lift.line unitInterval) φ

instance (r : Atlas G) : CompactSpace r.U := isCompact_iff_compactSpace.mp r.compact

open CutOverlaps.History

theorem atlas (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ j, G.map j x = x)
    (np : ¬ Markers.Projective G.map)
    (crowd : ¬ ∃ D, Cylinder.Separated G D) : Nonempty (Atlas G) := by
  let i := Classical.arbitrary σ
  have sys := Markers.interval G an
  obtain ⟨φ,T⟩ := Lift.trace sys.analytic
  have inter : (interior (unitInterval : Set ℝ)).Nonempty := by
    rw [unitInterval,interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  have ck : IsCompact (unitInterval : Set ℝ) := isCompact_Icc
  have core : Convex ℝ (unitInterval : Set ℝ) := convex_Icc _ _
  obtain ⟨S,H,b,a,sub,chart,tube,hb,hz,ha,ha',lin⟩ :=
    real_chart i T ck core inter ck core (Subset.refl _) G.mapsTo G.mapsTo sys.slope
  obtain ⟨d,hd,Ω,U,W,hU,cU,eye,conn,dom,closed,small,embed,q⟩ :=
    nested i tube chart.domain (Lift.line_compact ck) (Lift.line_convex core) sub
      (T.forward G.mapsTo)
  have ci := Lift.line_compact ck
  obtain ⟨p,q',fast⟩ := fast_of_no_lower ci.isBounded (T.forward G.mapsTo)
    (fun low => crowd (separated_of_lower T low))
  have other : ∃ z ∈ Lift.line unitInterval, z ≠ (b:ℂ) := by
    by_cases e : 0 = b
    · exact ⟨(1:ℝ),⟨1,by simp,rfl⟩,Complex.ofReal_injective.ne (e ▸ one_ne_zero)⟩
    exact ⟨(0:ℝ),⟨0,by simp,rfl⟩,Complex.ofReal_injective.ne e⟩
  have none : ¬ ∀ j, φ j b = b := fun fixed => T.moves moves ⟨_,hb,fixed⟩
  have preserved (j) := (dom.letters j).maps
  have ch := chart.restrict (subset_closure.trans small) dom.outer
  rcases chart_alternative fast chart tube dom.outer dom.connected closed small preserved
      (eye.trans dom.sub) ci (Lift.line_convex core).isPreconnected
      Lift.line_real (T.forward G.mapsTo) hb other hz lin ha ha' none with proj | motions
  · exfalso
    refine np (projective T ⟨d,hd,H,ch,preserved,?_⟩)
    intro j
    obtain ⟨A,B,C,D,det,rule⟩ := proj j
    refine ⟨A,B,C,D,det,?_⟩
    intro z h
    have result := rule _ (mem_image_of_mem H h)
    rwa [reindex,ch.rechart_at _ h] at result
  have hol : ConformalMap (thickening d (Lift.line unitInterval)) H :=
    ⟨ch.domain,ch.analytic,ch.regular,ch.injective⟩
  have upper := polynomial_charges i dom conn hol ⟨_,eye hb,hz⟩ motions ci eye
  exact ⟨φ,Ω,_,U,W,T,eye,dom,conn,embed,hU,cU,q,upper⟩

end DistinctPressure.PacketGain.Guarding
