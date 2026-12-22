import CutOverlaps.HistoryComplexBridge
import HolomorphicOverlaps.PlanePhysical

/-! Choose a connected observation domain inside the original complex
domain and a larger compact set in the inverse room. No regularity of
the boundary of the original compact core is required. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open Components

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem complex_pad [Finite A] (sys : RegularSystem φ K V)
    (compact : IsCompact K) (live : K.Nonempty) (conn : IsPreconnected K)
    (ambient : IsOpen E) (ke : K ⊆ E) :
    ∃ Ω W Δ U, K ⊆ Ω ∧ Ω ⊆ E ∧ DomainSystem Ω W φ ∧ Neighborhood Ω Δ φ ∧
      Δ ⊆ U ∧ IsCompact U ∧ K ⊆ W ∧ U ⊆ W ∧ W ⊆ V ∧ IsPreconnected W ∧
      RegularSystem φ U V := by
  obtain ⟨x,hx⟩ := live
  let W := connectedComponentIn (interior V ∩ E) x
  have op : IsOpen W := (isOpen_interior.inter ambient).connectedComponentIn
  have kw : K ⊆ W := conn.subset_connectedComponentIn hx (subset_inter sys.inside ke)
  have wv : W ⊆ V := (connectedComponentIn_subset _ _).trans
    (inter_subset_left.trans interior_subset)
  have we : W ⊆ E := (connectedComponentIn_subset _ _).trans inter_subset_right
  obtain ⟨r,hr,wide⟩ := compact.exists_cthickening_subset_open op kw
  let U := cthickening r K
  let Ω := connectedComponentIn (thickening (r/2) K) x
  have near : Ω ⊆ thickening (r/2) K := connectedComponentIn_subset _ _
  have inΩ : K ⊆ Ω := conn.subset_connectedComponentIn hx (self_subset_thickening (half_pos hr) _)
  have more : closure Ω ⊆ interior U :=
    (closure_mono near).trans ((closure_thickening_subset_cthickening _ _).trans
      ((cthickening_subset_thickening' hr (half_lt_self hr) _).trans
        (thickening_subset_interior_cthickening _ _)))
  have sub : closure Ω ⊆ W := more.trans (interior_subset.trans wide)
  have sys' : RegularSystem φ U V :=
    ⟨sys.compact,wide.trans ((connectedComponentIn_subset _ _).trans inter_subset_left),
      fun j => (sys.forward j).mono_right (self_subset_cthickening _),
      sys.strict,sys.injective,sys.regular⟩
  have dom : DomainSystem Ω W φ := by
    refine ⟨isOpen_thickening.connectedComponentIn,isPreconnected_connectedComponentIn,
      compact.isBounded.thickening.subset near,op,sub,?_,
      fun j => (sys.injective j).mono wv,?_,fun j =>
        ((sys.forward j).mono_left (sub.trans wv)).mono_right inΩ⟩
    · intro j
      have diff : DifferentiableOn ℂ (φ j) W :=
        fun _ h => (sys.differentiable j (wv h)).differentiableWithinAt
      exact diff.analyticOnNhd op
    intro j z hz
    obtain ⟨_,nz,h⟩ := sys.regular j z (wv (sub hz))
    rwa [h.hasDerivAt.deriv]
  obtain ⟨Δ,hd,hd'⟩ := dom.extend (inΩ hx) isOpen_interior more
  exact ⟨Ω,W,Δ,U,inΩ,(subset_closure.trans sub).trans we,dom,hd,
    hd'.trans interior_subset,compact.cthickening,kw,wide,wv,
    isPreconnected_connectedComponentIn,sys'⟩

end CutOverlaps.History
