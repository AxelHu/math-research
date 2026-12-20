import VariationTests.Decay

/-! The finite second moment bound from the estimates on the original
averages at each location and delay. The final term prices the tail
of the averaging expansion. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

def branchConstant (b : ℕ) (C a : ℝ) := timeConstant b C a * (2 / (1-a))

variable {J b : ℕ} {D E Ω : Type*}
  [Fintype Ω] [Fintype D] [Nonempty D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C a : ℝ} {w : Ω → ℝ} {d : ℕ → Ω → D} {pad : D}
  {v : ℕ → ℕ → (Fin (2*J) → D) → D → E} {X : ℕ → ℕ → Ω → E}

theorem removed_moment (hw : ∀ x, 0 ≤ w x) (hb : 0 < b) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (h1 : a < 1) (hr : Reduction J d pad v X)
    (hc : BranchBounds J b C a v) :
    (∑ x, w x * ‖∑ j ∈ range J, (X j 0 x - X j J x)‖ ^ 2) ≤
      2 * ((2*J : ℕ) : ℝ) * branchConstant b C a * (∑ x, w x) +
      8 * ((2*J/b+1 : ℕ) : ℝ) * branchConstant b C a * wordKL (2*J) w d := by
  have hn := envelope_nonneg b hC h1
  have he : 0 ≤ timeConstant b C a := by
    unfold timeConstant
    positivity
  have h := short_window (n := 2*J) (v := diagonal J v) d pad hw hb he ha h1
    (fun _ _ _ _ ht => hc.diagonal_gram hb hC ha h1 ht)
    (fun t _ => diagonal_centered v t)
  simpa only [hr.telescope, branchConstant] using h

omit [InnerProductSpace ℝ E] in
theorem with_tail {f g : ℕ → E} {L : ℝ} (h : ∀ j < J, ‖g j‖ ≤ L) :
    ‖∑ j ∈ range J, f j‖ ^ 2 ≤
      2 * ‖∑ j ∈ range J, (f j - g j)‖ ^ 2 + 2 * (J * L) ^ 2 := by
  have hg : ‖∑ j ∈ range J, g j‖ ≤ J * L := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s := range J) fun j hj => h j (mem_range.mp hj))
  rw [sum_sub_distrib]
  have hd : ‖∑ j ∈ range J, f j‖ ≤
      ‖∑ j ∈ range J, f j - ∑ j ∈ range J, g j‖ + J * L := by
    have hh := norm_add_le ((∑ j ∈ range J, f j) - (∑ j ∈ range J, g j))
      (∑ j ∈ range J, g j)
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add le_rfl hg)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  nlinarith only [sq_nonneg (‖∑ j ∈ range J, f j - ∑ j ∈ range J, g j‖ - J * L)]

theorem finite_branch_moment (hw : ∀ x, 0 ≤ w x) (hb : 0 < b) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (h1 : a < 1) (hr : Reduction J d pad v X)
    (hc : BranchBounds J b C a v) (tail : ∀ j < J, ∀ x, ‖X j J x‖ ≤ a ^ (3*J)) :
    (∑ x, w x * ‖∑ j ∈ range J, X j 0 x‖ ^ 2) ≤
      8 * J * branchConstant b C a * (∑ x, w x) +
      16 * ((2*J/b+1 : ℕ) : ℝ) * branchConstant b C a * wordKL (2*J) w d +
      2 * (J * a ^ (3*J)) ^ 2 * (∑ x, w x) := by
  calc
    _ ≤ 2 * (∑ x, w x * ‖∑ j ∈ range J, (X j 0 x - X j J x)‖ ^ 2) +
        2 * (J * a ^ (3*J)) ^ 2 * (∑ x, w x) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      refine (mul_le_mul_of_nonneg_left (with_tail (f := fun j => X j 0 x)
        (g := fun j => X j J x) (fun j hj => tail j hj x)) (hw x)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      have he := removed_moment hw hb hC ha h1 hr hc
      push_cast at he ⊢
      linarith only [he]

end VariationTests
