import OptimalGrids.Heat

/-! Finite Calderón–Zygmund splitting on disjoint sets selected at
height v. The ratio of the sizes of consecutive rectangles is eight. -/

noncomputable section

namespace OptimalGrids

open Finset

variable {Ω ι : Type*}

def weight (S : Finset Ω) (f : Ω → ℝ) := ∑ x ∈ S, |f x|

def rowMean (S : Finset Ω) (f : Ω → ℝ) := (∑ x ∈ S, f x) / (S.card:ℝ)

def oscillation [DecidableEq Ω] (S : Finset Ω) (f : Ω → ℝ) (x : Ω) :=
  if x ∈ S then f x - rowMean S f else 0

theorem constant_cost (S : Finset Ω) (f : Ω → ℝ) :
    (S.card:ℝ)*|rowMean S f| ≤ weight S f := by
  by_cases h : S.Nonempty
  · have hpos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr h
    rw [rowMean, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
    exact abs_sum_le_sum_abs _ _
  simp [not_nonempty_iff_eq_empty.mp h, weight]

theorem zero_oscillation (S : Finset Ω) (f : Ω → ℝ) :
    ∑ x ∈ S, (f x - rowMean S f) = 0 := by
  by_cases h : S.Nonempty
  · have hpos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr h
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, rowMean, mul_div_cancel₀ _ hpos.ne',
      sub_self]
  simp [not_nonempty_iff_eq_empty.mp h]

theorem oscillation_cost (S : Finset Ω) (f : Ω → ℝ) :
    ∑ x ∈ S, |f x - rowMean S f| ≤ 2*weight S f := by
  have h := sum_le_sum (s := S) fun x _ => abs_sub (f x) (rowMean S f)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  have h' := constant_cost S f
  unfold weight at *
  linarith

variable [DecidableEq Ω]

def smoothed (J : Finset ι) (B : ι → Finset Ω) (f : Ω → ℝ) (x : Ω) :=
  f x - ∑ i ∈ J, oscillation (B i) f x

variable {J : Finset ι} {B : ι → Finset Ω} {f : Ω → ℝ}

theorem smoothed_inside (hdis : (J : Set ι).PairwiseDisjoint B)
    {i : ι} (hi : i ∈ J) {x : Ω} (hx : x ∈ B i) :
    smoothed J B f x = rowMean (B i) f := by
  rw [smoothed, sum_eq_single_of_mem i hi]
  · simp [oscillation, hx]
  intro j hj hne
  have h : x ∉ B j := (disjoint_left.mp (hdis hi hj hne.symm)) hx
  simp [oscillation, h]

theorem smoothed_outside (f : Ω → ℝ) {x : Ω} (hx : x ∉ J.biUnion B) :
    smoothed J B f x = f x := by
  have h : ∀ i ∈ J, oscillation (B i) f x = 0 := by
    intro i hi
    have ho : x ∉ B i := fun hx' => hx (mem_biUnion.mpr ⟨i,hi,hx'⟩)
    simp [oscillation, ho]
  rw [smoothed, sum_eq_zero h, sub_zero]

variable [Fintype Ω]

theorem smoothed_weight (f : Ω → ℝ) (hdis : (J : Set ι).PairwiseDisjoint B) :
    weight univ (smoothed J B f) ≤ weight univ f := by
  have h₁ : weight (J.biUnion B) (smoothed J B f) ≤ weight (J.biUnion B) f := by
    rw [weight, weight, sum_biUnion hdis, sum_biUnion hdis]
    refine sum_le_sum fun i hi => ?_
    have h : (∑ x ∈ B i, |smoothed J B f x|) = ∑ _ ∈ B i, |rowMean (B i) f| :=
      sum_congr rfl fun _ hx => congrArg _ (smoothed_inside hdis hi hx)
    rw [h, sum_const, nsmul_eq_mul]
    exact constant_cost _ _
  have h₂ : weight (univ \ J.biUnion B) (smoothed J B f) = weight (univ \ J.biUnion B) f :=
    sum_congr rfl fun _ hx => congrArg _ (smoothed_outside _ (mem_sdiff.mp hx).2)
  have hs : J.biUnion B ⊆ univ := subset_univ _
  unfold weight at *
  rw [← sum_sdiff hs, ← sum_sdiff (f := fun x => |f x|) hs, h₂]
  exact add_le_add_right h₁ _

theorem smoothed_square (hdis : (J : Set ι).PairwiseDisjoint B)
    {v : ℝ} (hv : 0 < v) (hi : ∀ i ∈ J, weight (B i) f ≤ 8*v*(B i).card)
    (ho : ∀ x ∉ J.biUnion B, |f x| ≤ v) :
    l2sq (smoothed J B f) ≤ 8*v*weight univ f := by
  have hcap : ∀ x, |smoothed J B f x| ≤ 8*v := by
    intro x
    by_cases h : x ∈ J.biUnion B
    · obtain ⟨i, hh, hx⟩ := mem_biUnion.mp h
      rw [smoothed_inside hdis hh hx]
      have hp : (0:ℝ) < (B i).card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
      exact le_of_mul_le_mul_left (by linarith [constant_cost (B i) f, hi i hh]) hp
    rw [smoothed_outside f h]
    linarith [ho x h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (smoothed_weight f hdis) (by positivity))
  rw [l2sq, weight, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hcap x) (abs_nonneg _)

end OptimalGrids
