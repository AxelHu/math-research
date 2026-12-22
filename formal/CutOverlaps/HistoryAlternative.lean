import CutOverlaps.HistoryCenter
import CutOverlaps.HistoryCrowding

/-! The first-return dichotomy on the original real interval. A
projective coordinate on a tube around the comparison interval is the
only alternative to the full section law under product crowding. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Components

variable {A : Type*} [Fintype A] [Nonempty A] {φ : A → ℂ → ℂ}
    {f : A → ℝ → ℝ} {I K V : Set ℝ}

theorem projective_or_sections [CompactSpace K]
    (sys : RegularSystem f K V) (trace : Lift.Trace f φ K)
    (compact : IsCompact I) (interval : Convex ℝ I) (inter : (interior I).Nonempty)
    (core : Convex ℝ K) (inside : I ⊆ K)
    (bound : ∀ j, ∀ x ∈ K, 0 < |deriv (f j) x| ∧ |deriv (f j) x| < 1)
    (inv : ∀ j, MapsTo (f j) I I) (moves : ¬ ∃ x ∈ I, ∀ j, f j x = x)
    (crowd : Products.Crowding f I) :
    SimultaneouslyProjective (Lift.line K) φ ∨
      ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧ SectionLaw sys.extension B c₀ ℓ := by
  let i : A := Classical.arbitrary A
  have ck := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  have forward (j) : MapsTo (f j) K K := fun _ hx => sys.forward j (sys.sub hx)
  obtain ⟨S,H,b,a,sub,chart,tube,hb,hz,ha,ha',lin⟩ :=
    real_chart i trace compact interval inter ck core inside inv forward bound
  obtain ⟨d,hd,Ω,U,W,hU,cU,eye,conn,dom,closed,small,embed,q⟩ :=
    nested i tube chart.domain (Lift.line_compact ck) (Lift.line_convex core) sub
      (trace.forward forward)
  have traceI : Lift.Trace f φ I :=
    ⟨fun j => (trace.hol j).mono (image_mono inside),
      fun j _ hx => trace.eq j _ (inside hx),fun j _ hx => trace.slope j _ (inside hx)⟩
  have ci := Lift.line_compact compact
  obtain ⟨p,q',fast⟩ := fast_of_no_lower ci.isBounded (traceI.forward inv)
    (no_lower traceI (inter.mono interior_subset) inv crowd)
  have other : ∃ z ∈ Lift.line I, z ≠ (b:ℂ) := by
    obtain ⟨l,r,lr,eq⟩ := shape compact interval inter
    rw [eq]
    by_cases e : l = b
    · exact ⟨r,⟨r,right_mem_Icc.mpr lr.le,rfl⟩,Complex.ofReal_injective.ne (e ▸ lr.ne')⟩
    exact ⟨l,⟨l,left_mem_Icc.mpr lr.le,rfl⟩,Complex.ofReal_injective.ne e⟩
  have inΩ : Lift.line I ⊆ Ω := (image_mono inside).trans eye
  have none : ¬ ∀ j, φ j b = b := fun fixed => traceI.moves moves ⟨_,hb,fixed⟩
  have preserved (j) := (dom.letters j).maps
  have ch := chart.restrict (subset_closure.trans small) dom.outer
  rcases chart_alternative fast chart tube dom.outer dom.connected closed small preserved
      (inΩ.trans dom.sub) ci (Lift.line_convex interval).isPreconnected
      Lift.line_real (traceI.forward inv) hb other hz lin ha ha' none with proj | motions
  · left
    refine ⟨d,hd,H,ch,preserved,?_⟩
    intro j
    obtain ⟨A,B,C,D,det,rule⟩ := proj j
    refine ⟨A,B,C,D,det,?_⟩
    intro z h
    have result := rule _ (mem_image_of_mem H h)
    rwa [reindex,ch.rechart_at _ h] at result
  right
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have hol : ConformalMap (thickening d (Lift.line K)) H :=
    ⟨ch.domain,ch.analytic,ch.regular,ch.injective⟩
  have supp := polynomial_suppression i dom conn hol ⟨_,inΩ hb,hz⟩ motions
  exact interval_sections sys q trace (inter.mono (interior_mono inside))
    (eye.trans subset_closure) dom embed cU supp

theorem alternative [MeasurableSpace A] (r : Realized f I Unit) (e : Lift.Enclosure r)
    (compact : IsCompact I) (interval : Convex ℝ I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x) :
    ∃ g, Lift.Trace f g r.core ∧
      (SimultaneouslyProjective (Lift.line r.core) g ∨ r.Closing) := by
  have smooth (j) : AnalyticOnNhd ℝ (f j) r.core :=
    fun x hx => (e.smooth x (r.system.sub hx) j).1
  obtain ⟨g,trace⟩ := Lift.trace smooth
  refine ⟨g,trace,?_⟩
  by_cases proj : SimultaneouslyProjective (Lift.line r.core) g
  · exact Or.inl proj
  right
  intro crowd
  exact (projective_or_sections r.system trace compact interval inter e.inner r.contains
    (fun j x hx => (e.smooth x (r.system.sub hx) j).2) inv moves crowd).resolve_left proj

end CutOverlaps.History
