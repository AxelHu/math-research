import CutOverlaps.PacketGainGuardTrial
import CutOverlaps.PacketGainTraceRate
import CutOverlaps.PacketGainFreshWord
import CutOverlaps.HistoryAlternative
import CutOverlaps.HistoryStageSeparated

/-! Failure of real separation gives no exponential lower bound
for the complexified words. A single spelling suffices. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

def path (a : Piece G) : Path σ := (spelling (G := G) a.value.property).choose

theorem evaluate_path (T : Lift.Trace G.map φ unitInterval) (a : Piece G) (x : unitInterval) :
    composeMaps φ a.length (path a) x = ((a.act x:ℝ):ℂ) := by
  rw [T.words G.mapsTo _ _ x.property,← a.word_eq x]
  rfl

theorem evaluate_word (T : Lift.Trace G.map φ unitInterval) (a : Piece G) (x : unitInterval) :
    word φ (History.letters (path a) 0 a.length) x = ((a.act x:ℝ):ℂ) := by
  rw [History.word_at, evaluate_path T]

theorem separated_of_lower (T : Lift.Trace G.map φ unitInterval)
    (low : ExponentialLower φ (Lift.line unitInterval)) :
    ∃ E : ℕ, History.Cylinder.Separated G E := by
  obtain ⟨c,pos,check⟩ := low
  obtain ⟨E,small⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1/2:ℝ) < 1)
  refine ⟨E,?_⟩
  filter_upwards [eventually_gt_atTop 0] with d hd
  intro u v close
  let a : Piece G := ⟨d,u⟩
  let b : Piece G := ⟨d,v⟩
  let A := History.letters (path a) 0 d
  let B := History.letters (path b) 0 d
  have ea : A.length = d := History.letters_length _ _ _
  have eb : B.length = d := History.letters_length _ _ _
  by_contra ne
  have no : ¬ EqOn (word φ A) (word φ B) (Lift.line unitInterval) := by
    intro yes
    apply ne
    apply Subtype.ext
    apply LipEnd.extensional.mpr
    intro x
    apply Subtype.ext
    apply Complex.ofReal_injective
    exact (evaluate_word T a x).symm.trans
      ((yes (show (x.val:ℂ) ∈ Lift.line unitInterval from ⟨_,x.property,rfl⟩)).trans
        (evaluate_word T b x))
  have long := check A B (ea.trans eb.symm) no
  rw [ea] at long
  have strict : period (E*d) < c^d := by
    rw [period,tolerance_nat,pow_mul]
    exact pow_lt_pow_left₀ small (by positivity) hd.ne'
  apply strict.not_ge
  refine long.trans (csSup_le ((Lift.line_live (show (unitInterval : Set ℝ).Nonempty from ⟨0,by simp⟩)).image _) ?_)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change ‖word φ B x - word φ A x‖ ≤ _
  rw [norm_sub_rev,←dist_eq_norm,show word φ A x = _ from evaluate_word T a ⟨x,hx⟩,
    show word φ B x = _ from evaluate_word T b ⟨x,hx⟩,Complex.isometry_ofReal.dist_eq]
  exact close ⟨x,hx⟩

end DistinctPressure.PacketGain.Guarding
