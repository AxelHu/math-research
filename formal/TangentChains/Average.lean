import TangentChains.Multiplier

/-! A supporting convex combination. Equality at a positive-weight
index persists when every positive coefficient of one combination
is also positive in the other. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}
    {a b : ι → ℝ} {p : E}

def average (F : ι → E →ₗ[ℝ] ℝ) (a : ι → ℝ) : E →ₗ[ℝ] ℝ := ∑ i, a i • F i

theorem average_eval (F : ι → E →ₗ[ℝ] ℝ) (a : ι → ℝ) (p : E) :
    average F a p = ∑ i, a i * F i p := by
  simp only [average,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem average_continuous (F : ι → E →ₗ[ℝ] ℝ) (p : E) :
    Continuous (fun a => average F a p) := by
  simp only [average_eval]
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

theorem average_error (ha : a ∈ stdSimplex ℝ ι) (F : ι → E →ₗ[ℝ] ℝ)
    (p : E) (r : ℝ) : r - average F a p = ∑ i, a i * (r - F i p) := by
  simp only [average_eval,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ha.2,one_mul]

theorem average_le (ha : a ∈ stdSimplex ℝ ι) (hm : MaximumOn K F R) (hp : p ∈ K) :
    average F a p ≤ R p := by
  rw [← sub_nonneg,average_error ha]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha.1 i) (sub_nonneg.mpr ((hm p hp).1 i))

theorem average_transfer (ha : a ∈ stdSimplex ℝ ι) (hb : b ∈ stdSimplex ℝ ι)
    (hm : MaximumOn K F R) (hp : p ∈ K) (he : average F a p = R p)
    (hs : ∀ i, 0 < b i → 0 < a i) : average F b p = R p := by
  have hz := sub_eq_zero.mpr he.symm
  rw [average_error ha] at hz
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ha.1 i)
    (sub_nonneg.mpr ((hm p hp).1 i)))).mp hz
  rw [eq_comm,← sub_eq_zero,average_error hb]
  refine Finset.sum_eq_zero ?_
  intro i hi
  rcases (hb.1 i).eq_or_lt with h0|h0
  · rw [← h0,zero_mul]
  rw [(mul_eq_zero.mp (hh i hi)).resolve_left (hs i h0).ne',mul_zero]

theorem support_average (hc : ConeHyp K) (hm : MaximumOn K F R)
    {f : E →ₗ[ℝ] ℝ} (hn : ∀ p ∈ K, 0 ≤ R p + f p) :
    ∃ a ∈ stdSimplex ℝ ι, average F a + f ∈ DualPos K := by
  have hh (p : E) (hp : p ∈ K) : ∃ i, 0 ≤ (F i + f) p := by
    obtain ⟨i,hi⟩ := (hm _ hp).2
    exact ⟨i,by rw [LinearMap.add_apply,hi]; exact hn _ hp⟩
  obtain ⟨a,ha,he⟩ := multiplier hc (fun i => F i + f) hh
  refine ⟨a,ha,?_⟩
  intro x hx
  have hv := he x hx
  rw [LinearMap.add_apply,average_eval]
  simpa only [LinearMap.add_apply,mul_add,Finset.sum_add_distrib,
    ← Finset.sum_mul,ha.2,one_mul] using hv

end TangentChains.Reduction
