import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite positive probability table sorted by decreasing atom mass.
The likelihood ratio is normalized. Its ordering agrees with the masses,
including ties. A selection records the accepted mass of each atom. -/

noncomputable section
namespace BooleanLayers

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

structure Table (ι : Type*) [Fintype ι] [LinearOrder ι] where
  p : ι → ℝ
  w : ι → ℝ
  pos : ∀ i, 0 < p i
  positive : ∀ i, 0 < w i
  mass : ∑ i, p i = 1
  total : ∑ i, p i * w i = 1
  sorted : Antitone p
  rank : ∀ i j, w i ≤ w j ↔ p i ≤ p j
  varying : ∃ i j, p i ≠ p j

namespace Table

variable (T : Table ι)

def selected (A : Finset ι) (i : ι) := if i ∈ A then T.p i else 0

def size (A : Finset ι) := ∑ i, T.selected A i

def delta (A : Finset ι) :=
  (∑ i, |T.selected A i / T.size A - T.p i * T.w i|)/2

def splitTV (P : ℝ) (x : ι → ℝ) :=
  (∑ i, (|x i / P - x i * T.w i| + (T.p i - x i)*T.w i))/2

def overlap (P : ℝ) (x : ι → ℝ) := ∑ i, x i * min (1/P) (T.w i)

structure Feasible (P : ℝ) (x : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  cap : ∀ i, x i ≤ T.p i
  total : ∑ i, x i = P

theorem antitone : Antitone T.w :=
  fun i j hij => (T.rank j i).mpr (T.sorted hij)

theorem same (i j : ι) : T.w i = T.w j ↔ T.p i = T.p j := by
  rw [le_antisymm_iff, T.rank, T.rank, le_antisymm_iff]

theorem differs (i : ι) : ∃ j, T.w j ≠ T.w i := by
  obtain ⟨a,b,hab⟩ := T.varying
  by_cases h : T.w a = T.w i
  · exact ⟨b, fun e => hab ((T.same a b).mp (h.trans e.symm))⟩
  · exact ⟨a,h⟩

theorem feasible_selected (A : Finset ι) : T.Feasible (T.size A) (T.selected A) := by
  refine ⟨fun i => ?_, fun i => ?_, rfl⟩
  · unfold selected
    split
    · exact (T.pos i).le
    · exact le_rfl
  · unfold selected
    split
    · exact le_rfl
    · exact (T.pos i).le

theorem size_pos {A : Finset ι} (ha : A.Nonempty) : 0 < T.size A := by
  obtain ⟨i,hi⟩ := ha
  apply sum_pos' (fun j _ => (T.feasible_selected A).nonneg j)
  exact ⟨i,mem_univ _,by simpa [selected,hi] using T.pos i⟩

theorem size_le (A : Finset ι) : T.size A ≤ 1 :=
  (sum_le_sum (s := univ) (fun i _ => (T.feasible_selected A).cap i)).trans T.mass.le

theorem split_selected (A : Finset ι) :
    T.splitTV (T.size A) (T.selected A) = T.delta A := by
  unfold splitTV delta
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp [selected,hi]
  · simp [selected,hi,abs_of_pos (mul_pos (T.pos i) (T.positive i))]

theorem split_overlap {x : ι → ℝ} {P : ℝ} (hp : 0 < P) (hx : T.Feasible P x) :
    T.splitTV P x = 1 - T.overlap P x := by
  have hrow (i : ι) :
      |x i / P - x i * T.w i| + (T.p i - x i)*T.w i =
      x i / P + T.p i*T.w i - 2*(x i*min (1/P) (T.w i)) := by
    rw [show x i / P = x i * (1/P) by ring]
    rcases le_total (1/P) (T.w i) with h|h
    · rw [min_eq_left h,abs_of_nonpos
        (sub_nonpos.mpr (mul_le_mul_of_nonneg_left h (hx.nonneg i)))]
      ring
    · rw [min_eq_right h,abs_of_nonneg
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h (hx.nonneg i)))]
      ring
  have hdiv : (∑ i, x i / P) = 1 := by
    simp only [div_eq_mul_inv,← sum_mul,hx.total,mul_inv_cancel₀ hp.ne']
  unfold splitTV overlap
  simp only [hrow,sum_sub_distrib,sum_add_distrib,hdiv,← mul_sum,T.total]
  ring

theorem delta_overlap {A : Finset ι} (ha : A.Nonempty) :
    T.delta A = 1 - T.overlap (T.size A) (T.selected A) := by
  rw [← T.split_selected]
  exact T.split_overlap (T.size_pos ha) (T.feasible_selected A)

end Table
end BooleanLayers
