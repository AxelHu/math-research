import PeakCoeff.Link.SignedPeaks
import PeakCoeff.Link.LogSpan
import PeakCoeff.Link.PeakSigns
import PeakCoeff.Link.WordLaw

/-! Geometric conclusions in ambient and reduced coordinates,
including the primitive log step and the count in a half-open slice. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology PeakFlat.RenewalWordSummability
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule
variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : PeakSystem I V}

def annulus (X : Set V) (r a : ℝ) := {v ∈ X | a ≤ ‖v‖ ∧ ‖v‖ < a/r}

structure Geometry (P : Presentation T G) (S : (V →L[ℝ] V)ˣ) : Prop where
  lattice : LogSpan T.r (-Real.log (P.S.scale P.step))
  generated : S ∈ signed T
  step : P.Step S.val
  independent : ∀ U ∈ signed T, (∀ x, ‖U.val x‖=P.S.scale P.step*‖x‖) →
    ambientPeaks T.F T.θ U.val=ambientPeaks T.F T.θ S.val
  identified : ∀ v, v ∈ ambientPeaks T.F T.θ S.val ↔ ∃ u, P.Peak u ∧ (u:V)=v
  separated : ∃ B : ℝ, 0<B ∧ ∀ u, P.Peak u → ∀ v, P.Peak v → u≠v → ‖u‖ ≤ B*‖u-v‖
  finite : ∀ l b : ℝ, 0<l → {v ∈ ambientPeaks T.F T.θ S.val | l ≤ ‖v‖ ∧ ‖v‖ ≤ b}.Finite
  count : ∃ M : ℕ, 0<M ∧ Even M ∧ ∀ a : ℝ, 0<a →
    (annulus (ambientPeaks T.F T.θ S.val) (P.S.scale P.step) a).ncard=M
  boundary : ∀ l h : ℝ, 0<l → l<h → ∃ a ∈ Set.Ioo l h,
    ∀ v ∈ ambientPeaks T.F T.θ S.val, ‖v‖ ≠ a ∧ ‖v‖ ≠ a/P.S.scale P.step
  gap : ∀ l b η : ℝ, 0<l → 0<η → ∀ L : ℕ, ∃ (N : ℕ) (δ : ℝ), 0<δ ∧
    ∀ n B : ℕ, N ≤ B → B ≤ n → ∀ w : List I, wordDuration P.duration w ≤ n-B+L →
      ∀ x : V, l ≤ P.S.scale P.step^n*‖x‖ → P.S.scale P.step^n*‖x‖ ≤ b →
      (∀ v ∈ P.band l b, η ≤ P.S.scale P.step^(n-B)*‖x-P.center (P.step^n) v‖) →
      ‖T.F (wordMap T.L w x)‖ ≤ T.θ-δ

namespace Presentation
variable (P : Presentation T G)

theorem annulus_eq {U : V →L[ℝ] V} (hU : P.Step U) (a : ℝ) :
    annulus (ambientPeaks T.F T.θ U) (P.S.scale P.step) a=
      (fun v : peakSpace T => (v:V)) '' (P.slice a) := by
  ext x
  constructor
  · rintro ⟨h,hl,hu⟩
    obtain ⟨v,hv,rfl⟩ := (P.ambient_iff hU).mp h
    exact ⟨v,⟨hv,hl,hu⟩,rfl⟩
  · rintro ⟨v,⟨hv,hl,hu⟩,rfl⟩
    exact ⟨(P.ambient_iff hU).mpr ⟨v,hv,rfl⟩,hl,hu⟩

theorem geometry [Nontrivial V] {x : ℕ → V} (hx : T.Extremal x)
    (hc : ∀ y, T.F (-y)=(starRingEnd ℂ) (T.F y)) :
    ∃ S, Geometry P S := by
  obtain ⟨S,hS,hs⟩ := P.signed_exists
  refine ⟨S,P.log_span,hS,hs,fun _ hU h => P.step_independent hU hS h hs.norm,
    fun _ => P.ambient_iff hs,P.peaks_separated,fun _ _ hl => P.ambient_finite hs hl _,
    ?_,?_,fun _ b _ hl hη L => P.word_gap hl b hη L⟩
  · refine ⟨_,P.slice_positive hx one_pos,P.slice_even hc one_pos,fun a ha => ?_⟩
    rw [P.annulus_eq hs,Set.ncard_image_of_injective _ Subtype.val_injective]
    exact P.slice_count ha one_pos
  · intro l h hl hh
    obtain ⟨a,ha,hb⟩ := P.avoid_boundaries hl hh
    refine ⟨a,ha,fun v hv => ?_⟩
    obtain ⟨u,hu,rfl⟩ := (P.ambient_iff hs).mp hv
    exact hb _ hu

end Presentation
end PeakLink
