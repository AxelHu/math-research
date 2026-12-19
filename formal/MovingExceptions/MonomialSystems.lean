import MovingExceptions.Supports
import MovingExceptions.TensorBasis
import Mathlib.Algebra.Polynomial.Roots

/-! Computing the coordinate dimensions of finite systems of monomials.
Exponent vectors can be truncated by setting any subset of entries to zero. -/
namespace MovingExceptions
open Module Submodule

theorem univariate_powers (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n => fun x : ℝ => x^i.val) := by
  open Polynomial in
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have hp : (∑ j, Polynomial.C (c j) * Polynomial.X ^ j.val : Polynomial ℝ) = 0 := by
      apply Polynomial.funext
      intro x
      simpa [Polynomial.eval_finset_sum,Finset.sum_apply] using congrFun h x
    have he := congrArg (fun p : Polynomial ℝ => p.coeff i.val) hp
    simpa [Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using he

variable {σ ι : Type*} [Fintype σ] {n : ℕ}

noncomputable def mon (d : ι → σ → Fin n) (b : ι) (x : σ → ℝ) :=
  ∏ i, x i ^ (d b i).val

def active (d : ι → σ → Fin n) (b : ι) := {i | (d b i).val ≠ 0}

noncomputable def systemSpan (d : ι → σ → Fin n) := span ℝ (Set.range (mon d))

theorem mon_independent (d : ι → σ → Fin n) (hi : Function.Injective d) :
    LinearIndependent ℝ (mon d) := by
  classical
  let g := fun (_ : σ) (i : Fin n) (x : ℝ) => x ^ i.val
  exact (tensor_independent (N := fun _ => n) g (fun _ => univariate_powers n)).comp d hi

theorem mon_support (d : ι → σ → Fin n) (b : ι) : mon d b ∈ supportedOn (active d b) := by
  intro x y h
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : (d b i).val = 0
  · simp [hi]
  · rw [h (show i ∈ active d b from hi)]

theorem mon_vanish (d : ι → σ → Fin n) (b : ι) (x : σ → ℝ)
    (h : ∃ i ∈ active d b, x i = 0) : mon d b x = 0 := by
  obtain ⟨i,hi,hx⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx,zero_pow hi])

theorem mon_subspace [Fintype ι] (d : ι → σ → Fin n) (hi : Function.Injective d)
    (I : Set σ) [DecidablePred fun i => active d i ⊆ I] :
    finrank ℝ (part (systemSpan d) I) = Fintype.card {i // active d i ⊆ I} :=
  support_count (mon d) (active d) (mon_independent d hi) (mon_support d) (mon_vanish d) I

theorem mon_closed (d : ι → σ → Fin n)
    (down : ∀ b (I : Set σ), ∃ e, ∀ i, (d e i).val = (I.indicator (fun j => (d b j).val)) i) :
    FreezingClosed (systemSpan d) := by
  classical
  intro f hf I a
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨b,rfl⟩ := hf
    obtain ⟨e,he⟩ := down b I
    let c := ∏ i, if i ∈ I then (1:ℝ) else a i ^ (d b i).val
    have hv : mon d b ∘ freeze I a = c • mon d e := by
      funext x
      change (∏ i, freeze I a x i ^ (d b i).val) = c * ∏ i, x i ^ (d e i).val
      unfold c
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [he]
      by_cases h : i ∈ I <;> simp [freeze,h]
    rw [hv]
    exact smul_mem _ _ (subset_span (Set.mem_range_self e))
  | zero => exact (systemSpan d).zero_mem
  | add _ _ _ _ h₁ h₂ => exact (systemSpan d).add_mem h₁ h₂
  | smul r _ _ h => exact (systemSpan d).smul_mem r h

end MovingExceptions
