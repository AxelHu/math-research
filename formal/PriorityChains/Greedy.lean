import PriorityChains.Budget
import Mathlib.Data.Finset.Max

/-!
Bellman's principle for disjoint assignments. The gain from giving a
maximizing label its full set pays for all losses on the other labels.
The result applies to any finite measure space and unequal heights.
-/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {T E : ι → Set Ω} {h : ι → ℝ}
variable {S : Finset ι} {D : ℝ}

theorem loss_bound {x y b M : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hm : x*y ≤ M) :
    x*y^2 ≤ x*(y-b)^2 + 2*M*b := by
  linarith only [mul_le_mul_of_nonneg_right hm hb,mul_nonneg hx (sq_nonneg b)]

omit [Fintype ι] in
theorem intersection_total {B : Set Ω} (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hp : Pairwise (fun i j => Disjoint (E i) (E j))) (hB : MeasurableSet B) :
    ∑ i ∈ S, μ.real (E i ∩ B) ≤ μ.real B := by
  have hd : Set.PairwiseDisjoint (↑S) (fun i => E i ∩ B) := by
    intro i _ j _ hij
    exact (hp hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [← measureReal_biUnion_finset hd (fun i _ => (hE i).inter hB)]
  exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)

variable [DecidableEq ι]

omit [Fintype ι] in
theorem first_gain (hh : ∀ i, 0 < h i) (hE : ∀ i, MeasurableSet (E i))
    (hp : Pairwise (fun i j => Disjoint (E i) (E j))) {i : ι} (hi : i ∈ S)
    (hmax : ∀ j ∈ S, h j * μ.real (E j) ≤ h i * μ.real (E i))
    {B : Set Ω} (hB : MeasurableSet B) (hsub : E i ⊆ B) :
    ∑ j ∈ S, h j * (μ.real (E j))^2 ≤
      ∑ j ∈ S.erase i, h j * (μ.real (E j \ B))^2 + h i * (μ.real B)^2 := by
  let M := h i * μ.real (E i)
  have hn : 0 ≤ 2*M := mul_nonneg (by norm_num) (mul_nonneg (hh i).le measureReal_nonneg)
  have ht := intersection_total (μ := μ) (S := S) E hE hp hB
  rw [← sum_erase_add _ _ hi,Set.inter_eq_left.mpr hsub] at ht
  have hl : ∑ j ∈ S.erase i, h j * (μ.real (E j))^2 ≤
      ∑ j ∈ S.erase i, (h j * (μ.real (E j \ B))^2 + 2*M*μ.real (E j ∩ B)) := by
    apply sum_le_sum
    intro j hj
    have he : μ.real (E j \ B) = μ.real (E j)-μ.real (E j ∩ B) :=
      eq_sub_of_add_eq (measureReal_diff_add_inter hB)
    rw [he]
    exact loss_bound measureReal_nonneg (hh j).le (hmax j (mem_of_mem_erase hj))
  rw [sum_add_distrib,← mul_sum] at hl
  rw [← sum_erase_add _ _ hi]
  have hm := mul_le_mul_of_nonneg_left ht hn
  dsimp only [M] at hl hm
  linarith only [hl,hm,mul_nonneg (hh i).le (sq_nonneg (μ.real B-μ.real (E i)))]

theorem charges.of_after (hh : ∀ i, 0 < h i) (hT : ∀ i, MeasurableSet (T i))
    (hs : S.Nonempty)
    (ha : ∀ i ∈ S, charges μ T h (S.erase i) (D-h i*(μ.real (available T (i,S)))^2)) :
    charges μ T h S D := by
  intro E hE he hp
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun j => h j * μ.real (E j)) hs
  let B := available T (i,S)
  have hB : MeasurableSet B := available_measurable hT _
  have hF (j) : E j \ B ⊆ available T (j,S.erase i) := by
    intro ω hω
    obtain ⟨hj,hA⟩ := he j hω.1
    exact ⟨hj,(subset_erase_iff hA i).mpr (fun ht => hω.2 ⟨ht,hA⟩)⟩
  have hF' : Pairwise (fun j k => Disjoint (E j \ B) (E k \ B)) :=
    fun _ _ hjk => (hp hjk).mono Set.diff_subset Set.diff_subset
  have hc := ha i hi (fun j => E j \ B) (fun j => (hE j).diff hB) hF hF'
  exact (first_gain hh hE hp hi hmax hB (he i)).trans (le_sub_iff_add_le.mp hc)

end PriorityChains
