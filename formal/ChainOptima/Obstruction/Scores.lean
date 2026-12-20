import ChainOptima.Obstruction.Weights
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact masses of finite branches and a finite upper bound on all
point masses combined. -/

noncomputable section
namespace ChainOptima.Obstruction

open Node

variable {a b c : ℝ}

def score (a b c : ℝ) (n : ℕ) := a + b + c * r n - b * r n ^ 2

theorem prefix_sum (a b c : ℝ) (n : ℕ) :
    (∑ x ∈ prefixSet n, weight a b c x) = a + b * (1 - r n) := by
  rw [prefixSet,Finset.sum_insert (by simp),spineSet,
    Finset.sum_image (by intro x _ y _ hh; exact Node.spine.inj hh)]
  simp only [weight,← Finset.mul_sum,r_sum]

theorem branch_sum (a b c : ℝ) (n : ℕ) :
    (∑ x ∈ branch n, weight a b c x) = score a b c n := by
  rw [branch,Finset.sum_insert (by simp [prefixSet]),prefix_sum,weight,score]
  ring

theorem Legal.test_bound (h : Legal a b c) (i : ℕ) :
    weight a b c (test i) ≤ (a+c) * r i / 8 := by
  have hh : a * r i ^ 2 ≤ a := by
    apply mul_le_of_le_one_right h.root_nonneg
    rw [pow_two]
    exact (mul_le_of_le_one_right (r_pos i).le (r_lt i).le).trans (r_lt i).le
  have hx : c-2*b*r i + a*r i^2 ≤ a+c := by
    linarith only [hh,mul_nonneg h.spine_nonneg (r_pos i).le]
  unfold weight
  have hy := mul_le_mul_of_nonneg_left hx (r_pos i).le
  linarith only [hy]

theorem Legal.leaf_bound (h : Legal a b c) (i : ℕ) :
    weight a b c (leaf i) ≤ (b+c) * r i := by
  unfold weight
  linarith only [mul_nonneg h.spine_nonneg (sq_nonneg (r i))]

theorem Legal.cover_bound (h : Legal a b c) (n : ℕ) :
    (∑ x ∈ cover n, weight a b c x) ≤ a+b+(b+c)+(a+c) := by
  let E := (Finset.range (n+1)).image leaf
  let Z := (Finset.range (n+1)).image test
  have he : Disjoint (prefixSet n) E := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    simp [prefixSet] at hx
  have hz : Disjoint (prefixSet n ∪ E) Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    simp [prefixSet,E] at hx
  have hu (f : ℕ → Node) (hi : Function.Injective f) (A : ℝ)
      (ha : 0 ≤ A) (hh : ∀ i, weight a b c (f i) ≤ A * r i) :
      (∑ x ∈ (Finset.range (n+1)).image f, weight a b c x) ≤ A := by
    rw [Finset.sum_image hi.injOn]
    apply (Finset.sum_le_sum (fun i _ => hh i)).trans
    rw [← Finset.mul_sum,r_sum]
    exact mul_le_of_le_one_right ha (sub_le_self _ (r_pos n).le)
  have hm : 0 ≤ a+c := add_nonneg h.root_nonneg h.leaf_nonneg
  have h1 := hu leaf (fun _ _ h => Node.leaf.inj h) (b+c)
    (add_nonneg h.spine_nonneg h.leaf_nonneg) h.leaf_bound
  have h2 := hu test (fun _ _ h => Node.test.inj h) (a+c) hm (fun i =>
    (h.test_bound i).trans (div_le_self (mul_nonneg hm (r_pos i).le) (by norm_num)))
  rw [cover,Finset.sum_union hz,Finset.sum_union he,prefix_sum]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_of_le_one_right h.spine_nonneg (sub_le_self _ (r_pos n).le))) h1) h2

theorem Legal.beat_spine (h : Legal a b c) (hc : 0 < c) :
    ∃ n, a+b < score a b c n := by
  obtain ⟨n,hn⟩ := r_small h.spine_nonneg hc
  refine ⟨n,?_⟩
  unfold score
  linarith only [mul_lt_mul_of_pos_right hn (r_pos n)]

theorem Legal.test_below (h : Legal a b c) (hc : 0 < c) (i : ℕ) :
    weight a b c (test i) < score a b c 0 := by
  have hu := h.test_bound i
  have hh := mul_le_mul_of_nonneg_left (r_half i) (add_nonneg h.root_nonneg h.leaf_nonneg)
  rw [score,show r 0 = 1/2 by norm_num [r]]
  linarith only [hu,hh,h.root_nonneg,h.spine_nonneg,hc]

end ChainOptima.Obstruction
