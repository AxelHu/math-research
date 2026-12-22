import EntropySecondOrder.Tensor
import EntropyIncrements.GaussPair
import Mathlib.Tactic.LinearCombination

/-!
# Noise splitting as a contraction into columns

No centering is imposed on individual columns. The degree-zero mode is
included when computing the residual cost.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
namespace Normal
open EntropyIncrements.Gauss.Correlated

variable (B : Pair)

def scatter : H →ₗᵢ[ℝ] PairH := mixed B.ρ B.τ B.unit

def part (l : ℕ) : H →L[ℝ] H :=
  (ContinuousLinearMap.adjoint (lift l).toContinuousLinearMap).comp
    (scatter B).toContinuousLinearMap

theorem part_test (l : ℕ) (g f : H) :
    ⟪g,part B l f⟫ = ⟪lift l g,scatter B f⟫ :=
  ContinuousLinearMap.adjoint_inner_right (lift l).toContinuousLinearMap g (scatter B f)

theorem part_bessel (S : Finset ℕ) (f : H) :
    ∑ l ∈ S, ⟪part B l f,part B l f⟫ ≤ ⟪f,f⟫ := by
  let y (l : ℕ) := lift l (part B l f)
  have he : ⟪∑ l ∈ S, y l, ∑ l ∈ S, y l⟫ =
      ∑ l ∈ S, ⟪part B l f,part B l f⟫ := by
    rw [sum_inner]
    apply sum_congr rfl
    intro i hi
    rw [inner_sum]
    simp only [y,lift_inner]
    simp [hi]
  have hf : ⟪∑ l ∈ S, y l, scatter B f⟫ =
      ∑ l ∈ S, ⟪part B l f,part B l f⟫ := by
    rw [sum_inner]
    exact sum_congr rfl (fun i _ => (part_test B i _ _).symm)
  have hp := @real_inner_self_nonneg PairH _ _ (scatter B f - ∑ l ∈ S, y l)
  rw [inner_sub_left, inner_sub_right,inner_sub_right, (scatter B).inner_map_map,
    real_inner_comm (∑ l ∈ S, y l) (scatter B f), he,hf] at hp
  linarith only [hp]

theorem scatter_vec (t : ℝ) :
    scatter B (vec t) = tensor (vec (B.ρ*t)) (vec (B.τ*t)) := by
  apply Lp.ext
  let M := fun z : ℝ × ℝ => B.ρ*z.1 + B.τ*z.2
  have he : MeasurePreserving M (std.prod std) std := mix_std _ _ B.unit
  have h₁ : MeasurePreserving Prod.fst (std.prod std) std := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (std.prod std) std := measurePreserving_snd
  have h : ⇑(scatter B (vec t)) =ᵐ[std.prod std] (fun z => exp (t * M z)) :=
    (Lp.coeFn_compMeasurePreserving _ he).trans
      (he.quasiMeasurePreserving.ae_eq_comp (vec_ae t))
  filter_upwards [h, tensor_ae (vec (B.ρ*t)) (vec (B.τ*t)),
    h₁.quasiMeasurePreserving.ae_eq_comp (vec_ae (B.ρ*t)),
    h₂.quasiMeasurePreserving.ae_eq_comp (vec_ae (B.τ*t))] with z hz hy h₃ h₄
  simp only [Function.comp_apply] at h₃ h₄
  rw [hz,hy,h₃,h₄,← Real.exp_add]
  unfold M
  congr 1
  ring

def weight (k l : ℕ) := size (k+l) / (size k * size l) * B.ρ^k * B.τ^l

theorem vec_mode (k l : ℕ) (t : ℝ) :
    ⟪mode k,part B l (vec t)⟫ = weight B k l * ⟪mode (k+l),vec t⟫ := by
  rw [part_test,scatter_vec]
  change ⟪tensor (mode k) (mode l),_⟫ = _
  rw [tensor_inner,moment_mode,moment_mode,moment_mode]
  have he : tilt (B.ρ*t) * tilt (B.τ*t) = tilt t := by
    unfold tilt
    rw [← Real.exp_add]
    congr 1
    linear_combination t^2 / 2 * B.unit
  unfold weight
  rw [← he,pow_add,← mul_neg,← mul_neg,mul_pow,mul_pow]
  have h₁ := size_pos k
  have h₂ := size_pos l
  have h₃ := size_pos (k+l)
  field_simp

theorem part_mode (k l : ℕ) (f : H) :
    ⟪mode k,part B l f⟫ = weight B k l * ⟪mode (k+l),f⟫ := by
  let a := (ContinuousLinearMap.adjoint (part B l)) (mode k)
  have hx : a = weight B k l • mode (k+l) := by
    apply sub_eq_zero.mp
    apply orthogonal_vec_eq_zero
    intro t
    rw [real_inner_comm,inner_sub_left,real_inner_smul_left]
    unfold a
    rw [ContinuousLinearMap.adjoint_inner_left,vec_mode,sub_self]
  unfold a at hx
  rw [← ContinuousLinearMap.adjoint_inner_left,hx,real_inner_smul_left]

end Normal
end EntropySecondOrder
