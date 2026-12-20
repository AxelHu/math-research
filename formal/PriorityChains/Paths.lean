import PriorityChains.Differences

/-!
Unrolling the three-quarter-rate recursion. The list xs records the
heights of the larger sets already visited, from nearest to farthest.
Every choice contributes a starting factor or an edge to a shorter chain.
-/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

variable {ι : Type*} [DecidableEq ι]

def height (z : ι → ℝ) (i : ι) := (z i)^4

def rate (z : ι → ℝ) (i : ι) := (z i)^3

def paths (z : ι → ℝ) : ℕ → Finset ι → List ℝ → ℝ
  | 0, _, _ => 0
  | k+1, S, xs =>
    total (rate z) S * (total z S * (chain kernel xs (total (height z) S))^2 +
      ∑ i ∈ S, (z i)^5 * paths z k (S.erase i) (total (height z) S::xs))

theorem edge_factor {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (d b : ℝ) :
    (z^4*d^2 + (z^4)^2*b) / (z^3/w) = w * (z*d^2+z^5*b) := by
  field_simp

theorem paths_eq {z : ι → ℝ} (hz : ∀ i, 0 < z i) (n : ℕ)
    (S : Finset ι) (xs : List ℝ) :
    bound (height z) (rate z) n S (chain kernel xs) = paths z n S xs := by
  induction n generalizing S xs with
  | zero => rfl
  | succ k ih =>
    by_cases he : S = ∅
    · simp [he,bound,paths,total]
    have hw : 0 < total (rate z) S :=
      sum_pos (fun i _ => pow_pos (hz i) _) (nonempty_iff_ne_empty.mpr he)
    rw [bound,paths,show total z S = ∑ i ∈ S, z i from rfl,sum_mul,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← ih,show chain kernel (total (height z) S :: xs) =
      step (chain kernel xs) (total (height z) S) from rfl]
    exact edge_factor (hz i) hw _ _

theorem path_bound [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : ι → Set Ω} {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    (hT : ∀ i, MeasurableSet (T i)) (hd : 0 < sSup (costs μ 2 (height z) T)) :
    (numeratorRoot μ T (height z))^2 / sSup (costs μ 2 (height z) T) ≤
      paths z (Fintype.card ι) univ [] := by
  rw [← paths_eq hz,chain]
  exact measurable_bound (fun i => pow_pos (hz i) _) (fun i => pow_pos (hz i) _) hT hd

end PriorityChains
