import Mathlib.Analysis.RCLike.Basic
import CutOverlaps.HistoryDirectRecognition
import CutOverlaps.HistoryDirectSup

/-! Independence and stationarity of normalized chart frames. -/

/-! Scalar extension of #246, DirectOrbit. -/

noncomputable section

open Set Module Polynomial

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜]

variable {I : Set 𝕜} {V : Type*} [AddCommGroup V] [Module 𝕜 V] {d : ℕ}

/-- The pullbacks of all the monomials through degree d. -/
def ChartFrame (G : GermFields I V) (A : MarkerChart I) (F : Fin (d+1) → V) : Prop :=
  ∀ j (x : I), G.read (F j) x = A.C x ^ j.val / deriv A.C x

variable {G : GermFields I V} {A : MarkerChart I} {F : Fin (d+1) → V}

theorem ChartFrame.independent (hf : ChartFrame G A F) (hinf : I.Infinite) :
    LinearIndependent 𝕜 F := by
  unfold ChartFrame at hf
  have hi : InjOn A.C I := by
    intro x hx y hy hxy
    exact (A.left hx).symm.trans ((congrArg A.L hxy).trans (A.left hy))
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let P := ∑ k : Fin (d+1), C (c k) * X ^ k.val
  have he : P = 0 := by
    apply eq_of_infinite_eval_eq
    apply (hinf.image hi).mono
    rintro _ ⟨x, hx, rfl⟩
    have hv := congrFun (congrArg G.read hc) (⟨x,hx⟩ : I)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hf,
      map_zero, Pi.zero_apply, smul_eq_mul] at hv
    change P.eval (A.C x) = eval (A.C x) 0
    rw [eval_zero]
    have hw := congrArg (fun t => t * deriv A.C x) hv
    simpa only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X,
      Finset.sum_mul, mul_assoc, div_mul_cancel₀ _ (A.regular hx), zero_mul] using hw
  have h := congrArg (fun p : 𝕜[X] => p.coeff j.val) he
  simpa [P, finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using h

/-- Changing the coordinate by an affine map leaves the span unchanged
whenever the new frame has full rank. -/
theorem frame_span_of_affine (G : GermFields I V) (p r : I → 𝕜) (a b : 𝕜)
    (F H : Fin (d+1) → V)
    (hf : ∀ j x, G.read (F j) x = p x ^ j.val / r x)
    (hh : ∀ j x, G.read (H j) x = (a * p x + b) ^ j.val / (a * r x))
    (hfull : LinearIndependent 𝕜 H) :
    Submodule.span 𝕜 (range H) = Submodule.span 𝕜 (range F) := by
  letI := FiniteDimensional.span_of_finite 𝕜 (finite_range F)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let c := fun m => (a ^ m * b ^ (j.val - m) * ↑(j.val.choose m)) / a
    let U := fun m : ℕ => if h : m < d+1 then F ⟨m, h⟩ else 0
    have he : H j = ∑ m ∈ Finset.range (j.val+1), c m • U m := by
      apply G.faithful
      ext x
      simp only [hh, add_pow, div_eq_mul_inv, Finset.sum_mul, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := (Finset.mem_range.mp hm).trans_le j.isLt
      simp only [U, dif_pos hm', hf, c, mul_pow, div_eq_mul_inv, mul_inv]
      ring
    rw [he]
    apply Submodule.sum_mem
    intro m hm
    apply Submodule.smul_mem
    have hm' := (Finset.mem_range.mp hm).trans_le j.isLt
    simp only [U, dif_pos hm']
    exact Submodule.subset_span (mem_range_self _)
  · rw [finrank_span_eq_card hfull]
    exact finrank_range_le_card F

end CutOverlaps.History.Direct
