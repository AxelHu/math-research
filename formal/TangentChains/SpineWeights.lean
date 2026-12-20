import TangentChains.Tests
import TangentChains.AtomicLaw

/-! A root, a geometric spine, one terminal at each depth, and
isolated tests. At the j-th contact the entire j-th branch ties
the optimal isolated test. -/

noncomputable section
namespace TangentChains.Tests

open ChainOptima.Obstruction Node
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}
    {w : Witness K R} (b : Tests w) {p : E}

def weight : Node → E →ₗ[ℝ] ℝ
  | Node.root => b.offset - w.h
  | spine j => r j • w.h
  | leaf j => r j • w.h - w.change j
  | test j => b.isolated j

theorem nonneg (hp : p ∈ K) (x : Node) : 0 ≤ b.weight x p := by
  cases x with
  | root => exact sub_nonneg.mpr (b.root p hp)
  | spine j => exact mul_nonneg (r_pos j).le (w.face p hp).1
  | leaf j => exact sub_nonneg.mpr ((le_abs_self _).trans (w.bound j p hp))
  | test j => exact (b.legal p hp j).1

theorem prefix_sum (p : E) (j : ℕ) :
    (∑ x ∈ prefixSet j, b.weight x p) = b.offset p - r j * w.h p := by
  rw [prefixSet,Finset.sum_insert (by simp),spineSet,
    Finset.sum_image (by intro x _ y _ h; exact Node.spine.inj h)]
  simp only [weight,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,← Finset.sum_mul,r_sum]
  ring

theorem prefix_le (hp : p ∈ K) (j : ℕ) :
    (∑ x ∈ prefixSet j, b.weight x p) ≤ b.offset p := by
  rw [b.prefix_sum]
  exact sub_le_self _ (mul_nonneg (r_pos j).le (w.face _ hp).1)

theorem branch_sum (p : E) (j : ℕ) :
    (∑ x ∈ branch j, b.weight x p) = b.offset p - w.change j p := by
  rw [branch,Finset.sum_insert (by simp [prefixSet]),b.prefix_sum,
    weight,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem leaf_sum (hp : p ∈ K) (n : ℕ) :
    (∑ x ∈ (Finset.range (n+1)).image leaf, b.weight x p) ≤ 2 * w.h p := by
  rw [Finset.sum_image (by intro x _ y _ h; exact Node.leaf.inj h)]
  have hl (j : ℕ) : b.weight (leaf j) p ≤ r j * (2 * w.h p) := by
    rw [weight,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith only [(abs_le.mp (w.bound j p hp)).1]
  apply (Finset.sum_le_sum fun j _ => hl j).trans
  rw [← Finset.sum_mul,r_sum]
  exact mul_le_of_le_one_left (mul_nonneg zero_le_two (w.face _ hp).1)
    (sub_le_self _ (r_pos _).le)

theorem summable (hp : p ∈ K) : Summable (fun x => b.weight x p) := by
  have hs : Summable (fun j => b.isolated j p) :=
    summable_of_ne_finset_zero (s := b.finite.toFinset) fun j hj => by
      have hz : b.isolated j = 0 := by
        by_contra h
        exact hj (b.finite.mem_toFinset.mpr h)
      rw [hz,LinearMap.zero_apply]
  apply summable_of_sum_le (c := b.offset p + 2 * w.h p + ∑' j, b.isolated j p)
    (fun x => b.nonneg hp x)
  intro T
  obtain ⟨n,hT⟩ := cover_all T
  apply (Finset.sum_le_sum_of_subset_of_nonneg hT (fun x _ _ => b.nonneg hp x)).trans
  let L := (Finset.range (n+1)).image leaf
  let I := (Finset.range (n+1)).image test
  have h₁ : Disjoint (prefixSet n) L := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    simp [prefixSet] at hx
  have h₂ : Disjoint (prefixSet n ∪ L) I := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hi
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    simp [prefixSet,L] at hx
  rw [cover,Finset.sum_union h₂,Finset.sum_union h₁]
  refine add_le_add (add_le_add (b.prefix_le hp n) (b.leaf_sum hp n)) ?_
  unfold I
  rw [Finset.sum_image (by intro x _ y _ h; exact Node.test.inj h)]
  exact hs.sum_le_tsum _ (fun j _ => (b.legal p hp j).1)

end TangentChains.Tests
