module

public import PriceGeo.Interpolate
public import PriceTrunc

/-! Contracting the central register without charging its cut. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Geometry

open scoped InnerProductSpace

variable {X Y E : Type*} [Fintype X] [Fintype Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]


theorem matrix_cauchy {I : Type*} [Fintype I] (B D : I → ℂ) :
    ‖∑ i, B i * D i‖ ^ 2 ≤ (∑ i, ‖B i‖^2) * (∑ i, ‖D i‖^2) := by
  have h := norm_sum_le Finset.univ (fun i => B i * D i)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

def centerTest (B : Y × X → ℂ) (p : Y → ℝ) (v : X → E) (w : Y → E) : ℂ :=
  ∑ i, B i * ((√(p i.1) : ℂ) * ⟪v i.2,w i.1⟫_ℂ)

/-- w y is the conditional external vector after the adjoints of the
external contractions. The distribution p need not be uniform. -/
theorem central_bound (B : Y × X → ℂ) {d : ℝ} (p : Y → ℝ) (v : X → E) (w : Y → E)
    (hp : ∀ i, 0 ≤ p i) (hb : (∑ i, ‖B i‖ ^ 2) ≤ d)
    (hv : Orthonormal ℂ v) :
    ‖centerTest B p v w‖ ^ 2 ≤ d * ∑ y, p y * ‖w y‖^2 := by
  unfold centerTest
  refine (matrix_cauchy B _).trans
    (mul_le_mul hb ?_ (by positivity) ((by positivity : 0 ≤ ∑ i, ‖B i‖ ^ 2).trans hb))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,sq_sqrt (hp y)]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hv.sum_inner_products_le (w y)) (hp y)

/-- A projection to a larger subspace may be used to test extraction.
In the application it fixes the source core and frees its environment. -/
theorem central_extraction (B : Y × X → ℂ) {d b : ℝ} (p : Y → ℝ)
    (v : X → E) (w : Y → E) (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ y, p y = 1)
    (hb : (∑ i, ‖B i‖ ^ 2) ≤ d) (hv : Orthonormal ℂ v)
    (hk : ∀ i, v i ∈ K) (he : ∀ j, ‖K.starProjection (w j)‖ ≤ b) :
    ‖centerTest B p v w‖ ^ 2 ≤ d * b^2 := by
  have ht : centerTest B p v w = centerTest B p v (fun i => K.starProjection (w i)) := by
    unfold centerTest
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← K.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hk i.2)]
  rw [ht]
  refine (central_bound B p v _ hp hb hv).trans (mul_le_mul_of_nonneg_left ?_
    ((by positivity : 0 ≤ ∑ i, ‖B i‖ ^ 2).trans hb))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he y) 2) (hp y)
  rwa [← Finset.sum_mul,h1,one_mul] at hh

end Geometry
end PhasePrices
