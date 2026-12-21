import TwoLines.MassPowers
import TwoLines.CellWindows
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# A countable packing with controlled enlarged cost

The radius used for each centre can be arbitrarily small and need not
depend measurably on the centre. Euclidean balls of twice the radius
contain the prescribed max-norm windows. Vitali enlargement by four
gives a factor sixteen in the diameter.
-/

namespace TwoLines.MassCover

noncomputable section

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal

def small (p : ℂ × ℝ) := closedBall p.1 (2 * p.2)
def large (p : ℂ × ℝ) := closedBall p.1 (4 * (2 * p.2))

def eligible (μ : Measure ℂ) (d R : ℝ) := {p : ℂ × ℝ |
  0 < p.2 ∧ p.2 ≤ R ∧ ENNReal.ofReal p.2 ^ d ≤ μ (window p.1 p.2)}

theorem small_contains (p : ℂ × ℝ) : window p.1 p.2 ⊆ small p := by
  intro z hz
  rw [small, mem_closedBall, dist_comm, dist_eq_norm]
  exact norm_le_window hz

theorem large_ediam (p : ℂ × ℝ) : ediam (large p) ≤ ENNReal.ofReal (16 * p.2) := by
  apply ediam_le_of_forall_dist_le
  intro z hz w hw
  have hz' := mem_closedBall.mp hz
  have hw' := mem_closedBall.mp hw
  linarith [dist_triangle_right z w p.1]

variable {S : Set ℂ} {μ : Measure ℂ} {d R : ℝ} {U : Set (ℂ × ℝ)}

theorem select (h : ∀ z ∈ S, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal r ^ d ≤ μ (window z r)) (hR : 0 < R) :
    ∃ U : Set (ℂ × ℝ), U.Countable ∧ U ⊆ eligible μ d R ∧
      U.PairwiseDisjoint small ∧ S ⊆ ⋃ p : U, large p.val := by
  obtain ⟨U, hu, hp, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (eligible μ d R) Prod.fst (fun p => 2 * p.2) (2*R)
    (fun _ h => mul_le_mul_of_nonneg_left h.2.1 (by norm_num)) 4 (by norm_num)
  have hcount : U.Countable := by
    apply hp.countable_of_nonempty_interior
    intro p hU
    exact (nonempty_ball.mpr (mul_pos (by norm_num) (hu hU).1)).mono
      ball_subset_interior_closedBall
  refine ⟨U, hcount, hu, hp, ?_⟩
  intro z hz
  obtain ⟨r, hr, hm⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 R
    from Ioo_mem_nhdsGT hR).and (h z hz)).exists
  have he : (z,r) ∈ eligible μ d R := ⟨hr.1, hr.2.le, hm⟩
  obtain ⟨p, hp, hs⟩ := hc (z,r) he
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, hs (mem_closedBall_self (by dsimp; linarith [hr.1]))⟩

theorem large_cost (hd : 0 ≤ d) {p : ℂ × ℝ} (h : p ∈ eligible μ d R) :
    ediam (large p) ^ d ≤ ENNReal.ofReal 16 ^ d * μ (small p) := by
  apply (ENNReal.rpow_le_rpow (large_ediam p) hd).trans
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16), ENNReal.mul_rpow_of_nonneg _ _ hd]
  exact mul_le_mul_right (h.2.2.trans (measure_mono (small_contains p))) _

theorem cover_cost [IsProbabilityMeasure μ] [Countable U] (hd : 0 ≤ d)
    (hu : U ⊆ eligible μ d R) (hp : U.PairwiseDisjoint small) :
    (∑' p : U, ediam (large p.val) ^ d) ≤ ENNReal.ofReal 16 ^ d := by
  have hdisj : Pairwise (Function.onFun Disjoint (fun p : U => small p.val)) :=
    fun a b h => hp a.property b.property (fun he => h (Subtype.ext he))
  calc
    _ ≤ ∑' p : U, ENNReal.ofReal 16 ^ d * μ (small p.val) :=
      ENNReal.tsum_le_tsum fun p => large_cost hd (hu p.property)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj (fun _ => isClosed_closedBall.measurableSet)]
      exact mul_le_of_le_one_right (zero_le _) prob_le_one

end
end TwoLines.MassCover
