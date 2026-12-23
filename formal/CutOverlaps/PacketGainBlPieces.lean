import CutOverlaps.PacketGainBlExtend

noncomputable section
open Set Metric CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Localization
open Components Pressure Pressure.Interval AnalyticOverlaps.Field

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {r ε : ℝ} {k : ℕ}

namespace Extend

variable (E : Extend G r)

include E in
theorem piece (u : Piece G) :
    ∃ f : ℂ → ℂ, Tube f r 2 ∧ ∀ x, f (pt x) = pt (u.act x) := by
  let w := (spelling (G := G) u.value.property).choose
  obtain ⟨hol,maps,eq⟩ := E.compose u.length w
  refine ⟨composeMaps E.F u.length w,?_,?_⟩
  · intro x
    have sub : closedBall (pt x) (16*r) ⊆ domain (32*r) := by
      intro z hz
      exact mem_thickening_iff.mpr ⟨pt x,realInterval.ofReal_mem x.2,
        (mem_closedBall.mp hz).trans_lt (by linarith only [E.pos])⟩
    exact ⟨hol.mono sub,fun _ hz => E.size (maps (sub hz))⟩
  intro x
  exact (eq x x.2).trans (congrArg Complex.ofReal (u.word_eq x))

def gap (u v : Piece G) (x : unitInterval) := dist (u.act x) (v.act x)

include E in
theorem difference (u v : Piece G) :
    ∃ f : ℂ → ℂ, Tube f r 4 ∧ ∀ x, ‖f (pt x)‖ = gap u v x := by
  obtain ⟨f,hf,ef⟩ := E.piece u
  obtain ⟨g,hg,eg⟩ := E.piece v
  refine ⟨fun z => f z - g z,?_,?_⟩
  · intro x
    refine ⟨(hf x).smooth.sub (hg x).smooth,?_⟩
    intro z hz
    exact (norm_sub_le _ _).trans (by linarith only [(hf x).bound z hz,(hg x).bound z hz])
  intro x
  change ‖f (pt x) - g (pt x)‖ = _
  rw [ef,eg,←dist_eq_norm,pt_dist,gap]

end Extend
end DistinctPressure.PacketGain.Localization
