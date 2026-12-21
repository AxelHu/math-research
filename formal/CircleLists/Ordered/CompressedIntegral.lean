import CircleLists.Ordered.ComparedIntegral

/-! Compress the integral Gram matrix by the simultaneous square resolvent. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure W)
variable (f : Z → W → ℂ) (D : Ω → List (Mask Z W C))

variable [Fintype Z] [DecidableEq Z] {I J : Type*} [Fintype I] [Fintype J]
variable {F : I → Matrix Z Z ℂ} {E : J → Matrix Z Z ℂ} {L H B r : ℝ}
variable (h : Admissible D) (hf : ∀ z, MemLp (f z) 2 ν)
variable (A : Lists (upper μ ν f D) F E L H B)
include h hf A

theorem local_majorant :
    actual μ ν f D ≤ (H+B) • (1 : Matrix Z Z ℂ) + ∑ i, F i :=
  (ordered_tt μ ν f D h hf).trans (A.comparison (upper_psd μ ν f D h hf).isHermitian)

theorem resolvent_majorant (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ H+B) :
    damp r F * actual μ ν f D * (damp r F)ᴴ ≤
      (H+B+r*(Real.sqrt L/2)) • damp r F := by
  have hh : ∀ z, (hits A.support z:ℝ) ≤ (Real.sqrt L)^2 := by
    rw [Real.sq_sqrt hL.le]
    exact A.count
  have hh' := (local_majorant μ ν f D h hf A).trans
    (local_sum_le A.self A.supported hh (by positivity) hr hM)
  have hB := squares_psd (normal_hermitian A.self r)
  unfold damp
  apply (congruence hh' (resolvent (squares (normal r F)))).trans
  erw [Matrix.mul_smul,Matrix.smul_mul,Resolvent.left hB,Matrix.one_mul,Resolvent.adjoint hB]
  exact le_rfl

theorem compressed_le_one (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ H+B) :
    damp r F * actual μ ν f D * (damp r F)ᴴ ≤
      (H+B+r*(Real.sqrt L/2)) • (1 : Matrix Z Z ℂ) :=
  (resolvent_majorant μ ν f D h hf A hL hr hM).trans
    (order_scale (damp_le_one A.self r) (by positivity))

end Average

end CircleLists.Ordered
