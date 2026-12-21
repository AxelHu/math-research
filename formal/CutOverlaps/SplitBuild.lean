import CutOverlaps.SplitMass

/-! Build a finite probability law from a positive mass
vector. This construction will be used on each nonempty
fiber of a finite observation. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace CutOverlaps.Dictionary.Law

variable {n : ℕ} {E : Type*} (a : Fin n → ℝ)

def coins := Measure.sum fun i => ENNReal.ofReal (a i) • Measure.dirac i

theorem coins_single (i : Fin n) : coins a {i} = ENNReal.ofReal (a i) := by
  rw [coins,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ ne
  simp [ne]

theorem coins_one (pos : ∀ i, 0 < a i) (total : ∑ i, a i = 1) :
    IsProbabilityMeasure (coins a) := by
  constructor
  rw [coins,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => (pos i).le),total,ENNReal.ofReal_one]

def build (pos : ∀ i, 0 < a i) (total : ∑ i, a i = 1) (value : Fin n → E) : Law E where
  size := n
  mass := coins a
  prob := coins_one a pos total
  full i := by rw [coins_single]; exact ENNReal.ofReal_pos.mpr (pos i)
  value := value

theorem build_weight (pos : ∀ i, 0 < a i) (total : ∑ i, a i = 1)
    (value : Fin n → E) (i : Fin n) :
    (build a pos total value).weight i = a i := by
  change (coins a {i}).toReal = _
  rw [coins_single,ENNReal.toReal_ofReal (pos i).le]

end CutOverlaps.Dictionary.Law
