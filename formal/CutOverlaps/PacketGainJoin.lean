import CutOverlaps.PacketGainRecord

/-! A reading from actual finite reports. The low range uses the
entropy of the independent segments, the middle range uses only
information conditional on the recorded low label. -/

noncomputable section
open Set MeasureTheory CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def base (R U V : Cells Ω) := R.pair (U.pair V)

def reading (P X R U V M H Y : Cells Ω) (width η error : ℝ) : Reading where
  width := width
  eta := η
  coarse := entropy μ univ R (blank Ω)
  middle := entropy μ univ M (blank Ω)
  high := entropy μ univ H (blank Ω)
  label := entropy μ univ (base R U V) (blank Ω)
  posterior := entropy μ univ (base R U V) Y
  conditionalGain := cmi μ X Y (base R U V)
  partialInfo := cmi μ P Y (blank Ω)
  error := error

variable {P X R U V M H Y : Cells Ω} {width η error : ℝ}
  {n m : ℕ} {D L K θ : ℝ} {Q T : Packet}

theorem local_tests (record : P.refines X) (extras : P.refines (U.pair V))
    (target : X.refines R) (refine₁ : M.refines R) (refine₂ : H.refines M)
    (free : Separate μ X (U.pair V)) (segments : Separate μ U V)
    (err : 0 ≤ error) (wide : η * width ≤ θ * n)
    (new : (D - η) * width ≤ entropy μ univ U (blank Ω))
    (old : m * Q.information ≤ entropy μ univ V (blank Ω) + error)
    (posterior : entropy μ univ (base R U V) Y ≤ 3 * θ * n + error)
    (middle : (1-θ) * entropy μ univ M R ≤ cmi μ X ((base R U V).pair Y) R + error)
    (observed : cmi μ P Y (blank Ω) ≤ T.information)
    (cost : T.lyapunov ≤ L + m * Q.lyapunov + width + 7 * θ * n * K + error) :
    LocalTests (reading μ P X R U V M H Y width η error) Q T n m D L K θ θ θ := by
  have all : P.refines (base R U V) := (record.trans target).pair extras
  refine ⟨err,wide,entropy_nonneg _ MeasurableSet.univ _ _,
    Dictionary.Shared.monotone μ refine₁ _,Dictionary.Shared.monotone μ refine₂ _,
    ?_,posterior,?_,chain μ Y all record,observed,cost⟩
  · have both := paid_label μ (show U.refines U from fun _ _ h => h) segments
    simp only [reading,base,paid_label μ target free,both]
    linarith only [new,old]
  · rw [refinement_cost μ refine₁, base,
      middle_cost μ Y (fst R (U.pair V)) (target_side_info μ target free)] at middle
    exact middle

end DistinctPressure.PacketGain
