module

public import PricePlane.Highest
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Improved bound for the middle operation

The square of its operator norm is at most 2d-1. This replaces the
elementary d² bound when the full program is used at large powers.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Gate

theorem spectral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : Module.End ℂ E) (h : T.IsSymmetric)
    {C : ℝ} (hC : ∀ μ : ℝ, ∀ x : E, T x = (μ : ℂ) • x → x ≠ 0 → μ ≤ C) (x : E) :
    (inner ℂ x (T x)).re ≤ C * ‖x‖^2 := by
  let b := h.eigenvectorBasis rfl
  have hb (i) := hC (h.eigenvalues rfl i) (b i) (h.apply_eigenvectorBasis rfl i)
    (b.orthonormal.ne_zero i)
  rw [← b.repr.inner_map_map,← b.repr.norm_map x,PiLp.inner_apply,
    Complex.re_sum,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : b.repr (T x) i = (h.eigenvalues rfl i : ℂ) • b.repr x i :=
    h.eigenvectorBasis_apply_self_apply rfl x i
  rw [he,inner_smul_right,Complex.re_ofReal_mul,← RCLike.re_to_complex,
    inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

variable {B : Type*} [LinearOrder B] [Fintype B] {d : ℕ} (e : Fin d × Fin d ≃ B)

abbrev Tuple (B : Type*) (d : ℕ) := PiLp 2 (fun _ : Fin d => Space B)

def gramMap : Module.End ℂ (Tuple B d) where
  toFun v := WithLp.toLp 2 (back e (middle e v.ofLp))
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [back,middle,Finset.sum_add_distrib]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [back,middle,Finset.smul_sum]

theorem gram_inner (x y : Tuple B d) :
    inner ℂ x (gramMap e y) = ∑ i, inner ℂ (middle e x.ofLp i) (middle e y.ofLp i) := by
  rw [PiLp.inner_apply,inner_back]
  rfl

theorem hermitian : (gramMap e).IsSymmetric := by
  intro x y
  rw [← inner_conj_symm,gram_inner,gram_inner,map_sum]
  simp only [inner_conj_symm]

theorem rayleigh (x : Tuple B d) :
    (inner ℂ x (gramMap e x)).re ≤ (2*(d : ℝ)-1)*‖x‖^2 := by
  apply spectral _ (hermitian e)
  intro μ v he hv
  apply eigen_bound e (v := v.ofLp)
  · exact congrArg WithLp.ofLp he
  · exact fun h => hv (WithLp.ofLp_injective 2 h)

theorem improved (v : Fin d → Space B) :
    ∑ i, ‖middle e v i‖^2 ≤ (2*(d : ℝ)-1)*∑ i, ‖v i‖^2 := by
  have h := rayleigh e (WithLp.toLp 2 v)
  rw [gram_inner,Complex.re_sum,PiLp.norm_sq_eq_of_L2] at h
  simpa only [← RCLike.re_to_complex,inner_self_eq_norm_sq,WithLp.ofLp_toLp] using h

end PhasePrices.Plane.Gate
