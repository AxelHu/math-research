import JointImages.Digits.Averaging

/-!
# Separation by independent integer dilations

For each pair of distinct words we may fix a different differing coordinate.
If two samples agree away from it, their score differences are spaced at
least as far apart as the original alphabet. The size of that gap can be
arbitrarily small and is fixed before the block length tends to infinity.
-/

open Finset
noncomputable section
namespace JointImages.Digits

theorem seed_bounds {P : Finset ℝ} (hP : 2 ≤ P.card) :
    ∃ M : ℝ, 0 < M ∧ (∀ x ∈ P, |x| ≤ M) ∧
      ∃ g : ℝ, 0 < g ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → g ≤ |x - y| := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hP
  obtain ⟨z, _, hz⟩ := P.exists_max_image (fun x => |x|) ⟨a, ha⟩
  refine ⟨|z| + 1, by positivity, fun x hx => (hz x hx).trans (by linarith), ?_⟩
  let E := (P ×ˢ P).filter fun e => e.1 ≠ e.2
  have he : (a, b) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩
  obtain ⟨e, he', hmin⟩ := E.exists_min_image (fun e => |e.1 - e.2|) ⟨_, he⟩
  refine ⟨|e.1 - e.2|, abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp he').2), ?_⟩
  intro x hx y hy hn
  exact hmin (x, y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hn⟩)

theorem grid_gap {R : ℕ} {a b : Fin R} (h : a ≠ b) :
    1 ≤ |(a.val : ℝ) - b.val| := by
  have h' : a.val ≠ b.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne h' with hab | hba
  · apply le_trans _ (neg_le_abs _)
    have hs : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast hab
    linarith
  · apply le_trans _ (le_abs_self _)
    have hs : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast hba
    linarith

abbrev Word (P : Finset ℝ) (l : ℕ) := Fin l → ↥P
abbrev Sample (l R : ℕ) := Fin l → Fin R

variable {P : Finset ℝ} {l R : ℕ}

def score (u : Sample l R) (x : Word P l) : ℝ :=
  ∑ i, ((u i).val : ℝ) * (x i : ℝ)

theorem score_bound {M : ℝ} (hP : ∀ x ∈ P, |x| ≤ M)
    (u : Sample l R) (x : Word P l) : |score u x| ≤ (l : ℝ) * (R * M) := by
  calc
    _ ≤ ∑ i, |((u i).val : ℝ) * (x i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin l, (R : ℝ) * M := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast (u i).isLt.le) (hP _ (x i).property)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp

theorem score_change (u v : Sample l R) (i : Fin l) (x : Word P l)
    (h : ∀ j, j ≠ i → u j = v j) :
    score u x - score v x = ((u i).val - ((v i).val : ℝ)) * (x i : ℝ) := by
  rw [score, score, ← sum_sub_distrib, sum_eq_single i]
  · ring
  · intro j _ hj
    rw [h j hj, sub_self]
  · simp

def collisions (r : ℝ) (x y : Word P l) : Finset (Sample l R) :=
  univ.filter fun u => x ≠ y ∧ |score u x - score u y| < r

theorem collision_count {g r : ℝ} (hg : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → g ≤ |x - y|)
    (hr : 2 * r ≤ g) (x y : Word P l) :
    (collisions (R := R) r x y).card * R ≤ Fintype.card (Sample l R) := by
  by_cases hxy : x = y
  · simp [collisions, hxy]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine one_coordinate _ i ?_
  intro u hu v hv h
  have hu' := (mem_filter.mp hu).2.2
  have hv' := (mem_filter.mp hv).2.2
  by_contra hn
  have hl : g ≤ |(x i : ℝ) - (y i : ℝ)| :=
    hg _ (x i).property _ (y i).property (fun he => hi (Subtype.ext he))
  have he : score u x - score u y - (score v x - score v y) =
      ((u i).val - ((v i).val : ℝ)) * ((x i : ℝ) - (y i : ℝ)) := by
    rw [sub_sub_sub_comm, score_change u v i x h, score_change u v i y h, mul_sub]
  have hclose := (abs_sub (score u x - score u y) (score v x - score v y)).trans_lt
    (add_lt_add hu' hv')
  rw [he, abs_mul, ← two_mul] at hclose
  exact hclose.not_ge (hr.trans (hl.trans (le_mul_of_one_le_left (abs_nonneg _) (grid_gap hn))))

end JointImages.Digits
