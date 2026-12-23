import CutOverlaps.PacketGainTraceFuture
import CutOverlaps.PacketGainGuardRows

/-! Translate the holomorphic coding into actual equal-length
pieces, retaining the law on spellings even if products coincide. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

namespace Atlas
variable (r : Atlas G)
open TestGeometry

theorem supports (w : Path σ) (m : ℕ) :
    ∃ a : Scale.Support G.family.system m, ∀ x : unitInterval,
      composeMaps r.φ m w x = ((a.val • x : unitInterval) : ℝ) := by
  induction m with
  | zero =>
    exact ⟨(Piece.empty G).value,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    have mem : a.val * G.letter (w m) ∈ G.family.system.maps (m+1) :=
      History.Markers.extend _ a.property (G.mem_letters.mpr ⟨_,rfl⟩)
    refine ⟨⟨_,mem⟩,fun x => ?_⟩
    rw [composeMaps,Function.comp_apply,r.trace.eq _ _ x.property]
    exact ha (G.restrict _ x)

theorem spelling_at {U : Type} {ℓ : ℕ} (i : σ) (e : Word σ ℓ ≃ U) (u : U) :
    ∃ a : Scale.Support G.family.system ℓ,
      EqOn ((History.codec i e).map r.φ u) (r.read ⟨ℓ,a⟩) r.Δ := by
  let w := MobiusOverlaps.Cuts.extend (e.symm u)
  obtain ⟨a,ha⟩ := r.supports w ℓ
  have map : (History.codec i e).map r.φ u = composeMaps r.φ ℓ w := by
    rw [←History.word_at]
    simp only [Coding.map,History.codec,History.letters,w,read_extend]
  refine ⟨a,?_⟩
  rw [map]
  apply r.identical _ (r.smooth _)
  · intro x
    rw [ha,r.trace_at]
    rfl
  apply DifferentiableOn.analyticOnNhd _ r.domain.outer
  intro z hz
  exact (r.system.word_diff _ _ (r.system.sub (r.embed hz))).differentiableWithinAt

end Atlas
end DistinctPressure.PacketGain.Guarding
