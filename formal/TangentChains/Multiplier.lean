import TangentChains.Separating
import Mathlib.Analysis.Convex.StdSimplex

/-! A finite maximum nonnegative on a convex cone admits a
nonnegative convex combination. Separate the vector of all values
from the open negative orthant in the finite coordinate space. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} [Fintype ι]

theorem positive_functional (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ x, (∀ i, x i < 0) → L x < 0) :
    ∃ a ∈ stdSimplex ℝ ι, ∀ x, 0 ≤ L x → 0 ≤ ∑ i, a i * x i := by
  let u : ι → ℝ := fun _ => -1
  let v (i : ι) : ι → ℝ := Pi.single i 1
  have hu : L u < 0 := hL u (fun _ => neg_one_lt_zero)
  have hv (i : ι) : 0 ≤ L (v i) := by
    by_contra! hn
    let c := L u / L (v i)
    have hp : 0 ≤ c := div_nonneg_of_nonpos hu.le hn.le
    have he : L (u - c • v i) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul]
      unfold c
      rw [div_mul_cancel₀ _ hn.ne,sub_self]
    apply (hL _ _).ne he
    intro j
    have hx : 0 ≤ v i j := by
      by_cases h : j = i
      · simp [v,h]
      simp [v,Pi.single_eq_of_ne h]
    exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg hp hx)) neg_one_lt_zero
  have he (x : ι → ℝ) : L x = ∑ i, L (v i) * x i := by
    have h : x = ∑ i, x i • v i := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [v]
      · intro i _ hi
        simp [v,Pi.single_eq_of_ne hi.symm]
      simp
    conv_lhs => rw [h,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]
  let t := ∑ i, L (v i)
  have ht : 0 < t := by
    rw [he] at hu
    simpa [u,t] using hu
  refine ⟨fun i => t⁻¹ * L (v i),⟨fun i => mul_nonneg (inv_pos.mpr ht).le (hv i),?_⟩,?_⟩
  · rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  intro x hx
  simp only [mul_assoc,← Finset.mul_sum,← he]
  exact mul_nonneg (inv_pos.mpr ht).le hx

theorem multiplier (hc : ConeHyp K) (F : ι → E →ₗ[ℝ] ℝ)
    (hm : ∀ p ∈ K, ∃ i, 0 ≤ F i p) :
    ∃ a ∈ stdSimplex ℝ ι, ∀ p ∈ K, 0 ≤ ∑ i, a i * F i p := by
  let U : Set (ι → ℝ) := {x | ∀ i, x i < 0}
  let V := LinearMap.pi F '' K
  have ho : IsOpen U := by
    simp only [U,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hu : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    change a * x i + b * y i < 0
    rcases ha.eq_or_lt with hz|hz
    · rw [← hz,zero_add] at hab
      rw [← hz,zero_mul,zero_add,hab,one_mul]
      exact hy i
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hz (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i).le)
  have hv : Convex ℝ V := by
    have hk : Convex ℝ K := fun _ hx _ hy _ _ ha hb _ => hc.add (hc.scale ha hx) (hc.scale hb hy)
    exact hk.linear_image _
  have hd : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨p,hp,rfl⟩
    obtain ⟨i,hi⟩ := hm _ hp
    exact hi.not_gt (hx i)
  obtain ⟨L,u,hL,hu'⟩ := geometric_hahn_banach_open hu ho hv hd
  have hz : u ≤ 0 := by simpa using hu' _ ⟨0,hc.zero,rfl⟩
  obtain ⟨a,ha,he⟩ := positive_functional L.toLinearMap (fun x hx => (hL x hx).trans_le hz)
  refine ⟨a,ha,fun p hp => he (LinearMap.pi F p) ?_⟩
  change 0 ≤ L (LinearMap.pi F p)
  by_contra! hn
  have ht : 0 ≤ u / L (LinearMap.pi F p) + 1 := add_nonneg
    (div_nonneg_of_nonpos hz hn.le) zero_le_one
  have hh := hu' _ ⟨_,hc.scale ht hp,rfl⟩
  rw [map_smul,map_smul,smul_eq_mul,add_mul,div_mul_cancel₀ _ hn.ne,one_mul] at hh
  linarith only [hn,hh]

end TangentChains.Reduction
