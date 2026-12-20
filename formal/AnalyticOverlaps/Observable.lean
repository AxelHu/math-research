import AnalyticOverlaps.BinaryTest
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite observations of a hidden label. We use unnormalized masses
and count an output that never occurs as having entropy contribution zero. -/

noncomputable section
namespace AnalyticOverlaps.Test
open Real Finset

variable {Y : Type*} [Fintype Y]

def mass (x : Y → ℝ) := ∑ i, x i

def negEntropy (x : Y → ℝ) := ∑ i, L (x i) - L (mass x)

def gain (x y : Y → ℝ) := negEntropy x + negEntropy y - negEntropy (x+y)

lemma mass_add (x y : Y → ℝ) : mass (x+y) = mass x + mass y := by
  simp [mass, sum_add_distrib]

lemma mass_test {x : Y → ℝ} (hx : ∀ i, 0 ≤ x i) (E : Finset Y) :
    ∑ i ∈ E, x i ≤ mass x := by
  exact sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun i _ _ => hx i)

lemma gain_eq {x y : Y → ℝ} (ha : 0 < mass x) (hb : 0 < mass y) :
    gain x y = ∑ i, (L (x i) + L (y i) - L (x i + y i)
      - x i * log (mass x / (mass x + mass y))
      - y i * log (mass y / (mass x + mass y))) := by
  have hc := add_pos ha hb
  simp only [gain, negEntropy, mass_add, Pi.add_apply, sum_sub_distrib,
    sum_add_distrib, ← sum_mul, log_div ha.ne' hc.ne', log_div hb.ne' hc.ne']
  rw [show (∑ i, x i) = mass x from rfl, show (∑ i, y i) = mass y from rfl]
  unfold L
  ring

lemma gain_tilt {x y : Y → ℝ} (ha : 0 < mass x) (hb : 0 < mass y)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (E : Finset Y) (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ E, x i) * log t -
      (t-1)*(mass x/(mass x+mass y))*((∑ i ∈ E, x i) + ∑ i ∈ E, y i) ≤ gain x y := by
  classical
  have hc := add_pos ha hb
  have hs : mass x / (mass x+mass y) + mass y / (mass x+mass y) = 1 := by
    rw [← add_div, div_self hc.ne']
  rw [gain_eq ha hb, sum_mul, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  rw [← univ_inter E, ← sum_ite_mem]
  refine sum_le_sum fun i _ => ?_
  split
  · exact atom (hx i) (hy i) (div_pos ha hc) (div_pos hb hc) hs ht
  · simpa using atom (hx i) (hy i) (div_pos ha hc) (div_pos hb hc) hs zero_lt_one

/-- A single test accepts at least a β fraction of the smaller child's
mass. Its false acceptance is bounded both by a β/2 fraction of the
larger child's mass and by the mass of the smaller child. -/
def Detects (β : ℝ) (x y : Y → ℝ) : Prop :=
  0 < mass x ∧ mass x ≤ mass y ∧ ∃ E : Finset Y,
    β * mass x ≤ ∑ i ∈ E, x i ∧
    ∑ i ∈ E, y i ≤ β * mass y / 2 ∧
    ∑ i ∈ E, y i ≤ mass x

theorem split_information {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {x y : Y → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hdet : Detects β x y) :
    β ^ 3 * h (mass x) (mass y) ≤ 193 * gain x y := by
  obtain ⟨ha, hab, E, hu, hv, hv1⟩ := hdet
  exact split ha hab hβ hβ1 hu (mass_test hx E) hv hv1
    (gain_tilt ha (ha.trans_le hab) hx hy E)

end AnalyticOverlaps.Test
