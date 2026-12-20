import TangentChains.IsolatedTests
import TangentChains.AtomicLaw

/-! The geometric spine has no terminal weights. Each prefix
misses an explicit geometric multiple of the nonnegative form. -/

noncomputable section
namespace TangentChains.Comb

open ChainOptima.Obstruction Node
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}
    {h : E →ₗ[ℝ] ℝ} (b : Comb K R h) {p : E}

def weight : Node → E →ₗ[ℝ] ℝ
  | Node.root => b.offset - h
  | spine j => r j • h
  | leaf _ => 0
  | test j => b.isolated j

theorem nonneg (hp : p ∈ K) (x : Node) : 0 ≤ b.weight x p := by
  cases x with
  | root => exact sub_nonneg.mpr (b.root p hp)
  | spine j => exact mul_nonneg (r_pos j).le (b.face p hp).1
  | leaf _ => exact le_rfl
  | test j => exact (b.legal p hp j).1

theorem prefix_sum (p : E) (j : ℕ) :
    (∑ x ∈ prefixSet j, b.weight x p) = b.offset p - r j * h p := by
  rw [prefixSet,Finset.sum_insert (by simp),spineSet,
    Finset.sum_image (by intro x _ y _ h; exact Node.spine.inj h)]
  simp only [weight,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,← Finset.sum_mul,r_sum]
  ring

theorem prefix_le (hp : p ∈ K) (j : ℕ) :
    (∑ x ∈ prefixSet j, b.weight x p) ≤ b.offset p := by
  rw [b.prefix_sum]
  exact sub_le_self _ (mul_nonneg (r_pos j).le (b.face _ hp).1)

theorem branch_sum (p : E) (j : ℕ) :
    (∑ x ∈ branch j, b.weight x p) = b.offset p - r j * h p := by
  rw [branch,Finset.sum_insert (by simp [prefixSet]),b.prefix_sum,weight,
    LinearMap.zero_apply,zero_add]

theorem summable (hp : p ∈ K) : Summable (fun x => b.weight x p) := by
  have hs : Summable (fun j => b.isolated j p) :=
    summable_of_ne_finset_zero (s := b.finite.toFinset) fun j hj => by
      have hz : b.isolated j = 0 := by
        by_contra h
        exact hj (b.finite.mem_toFinset.mpr h)
      rw [hz,LinearMap.zero_apply]
  apply summable_of_sum_le (c := b.offset p + ∑' j, b.isolated j p)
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
  have he : ∑ x ∈ L, b.weight x p = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rfl
  rw [he,add_zero]
  refine add_le_add (b.prefix_le hp n) ?_
  unfold I
  rw [Finset.sum_image (by intro x _ y _ h; exact Node.test.inj h)]
  exact hs.sum_le_tsum _ (fun j _ => (b.legal p hp j).1)

end TangentChains.Comb
