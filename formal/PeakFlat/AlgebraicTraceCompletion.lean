import PeakFlat.PisotTraceLattice
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Analysis.Complex.Basic

/-! Arithmetic completion after the Pisot classification. The trace of an
algebraic coefficient times powers of an algebraic integer has one
denominator, and omitting contracting embeddings costs exponentially little. -/
noncomputable section
namespace PeakFlat.AlgebraicTraceCompletion
open Finset Filter

variable (K : Type*) [Field K] [NumberField K]

local instance : DecidableEq (K →ₐ[ℚ] ℂ) := Classical.decEq _

theorem trace_power_bounded_denominator (a z : K) (ha : IsIntegral ℤ a) :
    ∃ D : ℕ,0<D ∧ ∀ n : ℕ,∃ u : ℤ,
      (Algebra.trace ℚ K (z*a^n) : ℝ)=(u:ℝ)/(D:ℝ) := by
  have hz0 : IsAlgebraic ℤ z := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) z)
  obtain ⟨d,hd,hz⟩ := hz0.exists_integral_multiple
  have hd0 : 0<d.natAbs := Int.natAbs_pos.mpr hd
  have hz' : IsIntegral ℤ ((d.natAbs:ℤ) • z) := by
    by_cases h : 0≤d
    · simpa only [Int.natAbs_of_nonneg h] using hz
    · rw [show (d.natAbs:ℤ)=-d from Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]
      simpa only [neg_smul] using hz.neg
  refine ⟨d.natAbs,hd0,fun n=>?_⟩
  have hInt : IsIntegral ℤ ((d.natAbs:ℤ) • (z*a^n)) := by
    rw [← smul_mul_assoc]
    exact hz'.mul (ha.pow n)
  have hT := Algebra.isIntegral_trace (R:=ℤ) (L:=ℚ) hInt
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hT
  refine ⟨u,?_⟩
  have hu' : (u:ℚ)=(d.natAbs:ℚ)*Algebra.trace ℚ K (z*a^n) := by
    simpa only [map_zsmul,Int.cast_smul_eq_zsmul,Int.cast_natCast,smul_eq_mul,
      eq_intCast] using hu
  have E : (u:ℝ)=(d.natAbs:ℝ)*(Algebra.trace ℚ K (z*a^n) : ℝ) := by exact_mod_cast hu'
  exact (eq_div_iff (by exact_mod_cast hd0.ne')).mpr (by simpa only [mul_comm] using E.symm)

theorem trace_embedding_completion (a z : K) (A : Finset (K →ₐ[ℚ] ℂ)) {q : ℝ}
    (hSmall : ∀ σ ∉ A,‖σ a‖≤q) (n : ℕ) :
    let C := ∑ σ ∈ univ \ A,‖σ z‖
    |(∑ σ ∈ A,σ z*(σ a)^n).re-(Algebra.trace ℚ K (z*a^n) : ℝ)|≤C*q^n := by
  classical
  dsimp only
  have ht : (Algebra.trace ℚ K (z*a^n) : ℂ)=∑ σ : K →ₐ[ℚ] ℂ,σ z*(σ a)^n := by
    simpa only [map_mul,map_pow,eq_ratCast] using
      (trace_eq_sum_embeddings (K:=ℚ) (L:=K) (E:=ℂ) (x:=z*a^n))
  have hs := Finset.sum_sdiff (s₁:=A) (s₂:=univ) (Finset.subset_univ A)
      (f:=fun σ : K →ₐ[ℚ] ℂ=>σ z*(σ a)^n)
  have ht' : ((∑ σ ∈ univ \ A,σ z*(σ a)^n)+(∑ σ ∈ A,σ z*(σ a)^n)).re =
      (Algebra.trace ℚ K (z*a^n) : ℝ) := by
    rw [hs,←ht,Complex.ratCast_re]
  let T := ∑ σ ∈ univ \ A,σ z*(σ a)^n
  have hE : (∑ σ ∈ A,σ z*(σ a)^n).re-(Algebra.trace ℚ K (z*a^n) : ℝ)=-T.re := by
    rw [Complex.add_re] at ht'
    dsimp only [T]
    linarith only [ht']
  rw [hE,abs_neg,Finset.sum_mul]
  calc
    |T.re| ≤ ‖T‖ := Complex.abs_re_le_norm T
    _ ≤ ∑ σ ∈ univ \ A, ‖σ z*(σ a)^n‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hSmall σ (Finset.mem_sdiff.mp hσ).2) n)
        (norm_nonneg _)

theorem completed_trace_exists_from_embeddings (a z : K) (ha : IsIntegral ℤ a)
    (A : Finset (K →ₐ[ℚ] ℂ)) {q : ℝ}
    (hSmall : ∀ σ ∉ A,‖σ a‖≤q) :
    ∃ (D : ℕ) (C : ℝ) (trace : ℕ→ℝ),0<D ∧ 0≤C ∧
      (∀ n,∃ u : ℤ,trace n=(u:ℝ)/(D:ℝ)) ∧
      (∀ n, |(∑ σ ∈ A,σ z*(σ a)^n).re-trace n|≤C*q^n) := by
  classical
  obtain ⟨D,hD,hR⟩ := trace_power_bounded_denominator K a z ha
  exact ⟨D,∑ σ ∈ univ \ A,‖σ z‖,fun n=>(Algebra.trace ℚ K (z*a^n):ℝ),hD,
    Finset.sum_nonneg (fun _ _=>norm_nonneg _),hR,trace_embedding_completion K a z A hSmall⟩

#print axioms completed_trace_exists_from_embeddings
end PeakFlat.AlgebraicTraceCompletion
