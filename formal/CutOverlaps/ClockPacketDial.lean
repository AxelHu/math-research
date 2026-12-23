import CutOverlaps.HistoryStageDraw
import CutOverlaps.HistoryCylinderAnchor
import CutOverlaps.ClockPacketOriginal

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open History.Cylinder Pressure.Interval ProbabilityTheory
open scoped ENNReal

/-- A marker index with a uniform positive lower bound for each
fixed initial segment of the indices, followed by the true clock. -/
abbrev Dial (s h : ℕ) := Fin (s+1) × Fin (h+1)

def weight (s : ℕ) (a : Fin (s+1)) : ℝ := (1/2 : ℝ)^a.val

theorem weight_pos (s : ℕ) (a : Fin (s+1)) : 0 < weight s a := by
  unfold weight
  positivity

theorem total_pos (s : ℕ) : 0 < ∑ a, weight s a :=
  Finset.sum_pos (fun a _ => weight_pos s a) Finset.univ_nonempty

theorem total_le (s : ℕ) : ∑ a, weight s a ≤ 2 := by
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun a => (1/2:ℝ)^a)]
  have h := geom_sum_mul (1/2 : ℝ) (s+1)
  linarith only [h,show 0 ≤ (1/2:ℝ)^(s+1) by positivity]

def markerPMF (s : ℕ) : PMF (Fin (s+1)) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (weight s a / ∑ i, weight s i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun a _ => (div_pos (weight_pos s a) (total_pos s)).le),
      ←Finset.sum_div,div_self (total_pos s).ne',ENNReal.ofReal_one])

def markerLaw (s : ℕ) := (markerPMF s).toMeasure

instance marker_prob (s : ℕ) : IsProbabilityMeasure (markerLaw s) := by
  unfold markerLaw
  infer_instance

theorem marker_mass (s : ℕ) (a : Fin (s+1)) :
    (1/2:ℝ)^(a.val+1) ≤ (markerLaw s).real {a} := by
  rw [measureReal_def,markerLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change _ ≤ (ENNReal.ofReal (weight s a / ∑ i, weight s i)).toReal
  rw [ENNReal.toReal_ofReal (div_pos (weight_pos s a) (total_pos s)).le,pow_succ,
    ←div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left (weight_pos s a).le (total_pos s) (total_le s)

abbrev dialLaw (s h : ℕ) : Measure (Dial s h) := (markerLaw s).prod (coin (h+1))

variable {σ : Type*} [Fintype σ] [Nonempty σ] (G : Generators σ) (f g : σ)

def mark (s : ℕ) (a : Fin (s+1)) : Piece G :=
  (anchor G f a.val).join (anchor G g (s-a.val))

def dial (s h : ℕ) (z : Dial s h) : Piece G :=
  (mark G f g s z.1).join (anchor G f z.2.val)

theorem dial_length (s h : ℕ) (z : Dial s h) :
    (dial G f g s h z).length = s + z.2.val := by
  change z.1.val + (s-z.1.val) + z.2.val = _
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ z.1.isLt)]

end DistinctPressure.PacketGain.Clock
