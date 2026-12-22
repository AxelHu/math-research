import EntropySecondOrder.Orthogonal
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Completeness via the generating vectors

The exponential correlation series from paper 341 gives exact finite
projection errors for a dense family. No moment determinacy assumption
on the discrete signal is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
namespace Normal

def projection (S : Finset ℕ) (f : H) := ∑ i ∈ S, ⟪mode i,f⟫ • mode i

theorem projection_error (S : Finset ℕ) (f : H) :
    ‖projection S f - f‖^2 = ⟪f,f⟫ - ∑ i ∈ S, ⟪mode i,f⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_comm (x := projection S f) (y := f)]
  unfold projection
  rw [orthonormal.inner_sum, sum_inner]
  simp only [starRingEnd_apply,star_trivial,real_inner_smul_left,sq]
  ring

theorem vec_parseval (t : ℝ) :
    HasSum (fun n => ⟪mode n,vec t⟫^2) ⟪vec t,vec t⟫ := by
  apply (Rep.gen t).hasSum_sq.congr_fun
  intro n
  rw [moment_mode,div_pow,size_sq,mul_pow,mul_pow,← pow_mul,← pow_mul,
    mul_comm n 2,pow_mul,pow_mul,neg_sq]

theorem vec_in_closure (t : ℝ) :
    vec t ∈ (Submodule.span ℝ (Set.range mode)).topologicalClosure := by
  have ht : Tendsto (fun S => projection S (vec t)) atTop (𝓝 (vec t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ha : Tendsto (fun S => ‖projection S (vec t) - vec t‖^2) atTop (𝓝 0) := by
      simp_rw [projection_error]
      have h' : Tendsto (fun S : Finset ℕ => ∑ i ∈ S, ⟪mode i,vec t⟫ ^ 2)
          atTop (𝓝 ⟪vec t,vec t⟫) := vec_parseval t
      simpa only [sub_self] using h'.const_sub ⟪vec t,vec t⟫
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ha.sqrt
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
  apply Eventually.of_forall
  intro S
  apply Submodule.le_topologicalClosure
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem modes_span : ⊤ ≤ (Submodule.span ℝ (Set.range mode)).topologicalClosure := by
  have hv : Submodule.span ℝ (Set.range vec) ≤
      (Submodule.span ℝ (Set.range mode)).topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact vec_in_closure t
  have H := Submodule.topologicalClosure_minimal _ hv (Submodule.isClosed_topologicalClosure _)
  rw [Submodule.dense_iff_topologicalClosure_eq_top.mp dense_vec] at H
  exact H

def basis : HilbertBasis ℕ ℝ H := HilbertBasis.mk orthonormal modes_span

theorem parseval (f : H) : HasSum (fun n => ⟪mode n,f⟫^2) ⟪f,f⟫ := by
  have h := basis.hasSum_inner_mul_inner f f
  rw [basis,HilbertBasis.coe_mk] at h
  apply h.congr_fun
  intro n
  rw [real_inner_comm f,sq]

end Normal
end EntropySecondOrder
