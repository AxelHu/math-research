import PeakFlat.ActualArray
import Mathlib.Tactic

/-! From the normalized lower energy and uniform upper block bounds,
a positive fraction of the actual frequency factors are above the
required cutoff. -/
noncomputable section
namespace PeakFlat.ManyFrequencyBlocks
open Finset MeasureTheory
open ActualFourierLaw
open scoped RealInnerProductSpace
variable {I : Type*} [Fintype I]

theorem many_large_entries_of_energy (f : I→ℝ) {a B : ℝ}
    (ha : 0<a) (hB : 0<B) (hUpper : ∀ i,f i≤B)
    (hSum : a*Fintype.card I≤∑ i,f i) :
    ∃ good : Finset I, a/(2*B)*Fintype.card I≤good.card ∧ ∀ i∈good,a/2≤f i := by
  classical
  let G := (univ : Finset I).filter (fun i=>a/2≤f i)
  let K := (univ : Finset I).filter (fun i=>¬a/2≤f i)
  have hPart : ∑ i∈G,f i + ∑ i∈K,f i=∑ i,f i :=
    Finset.sum_filter_add_sum_filter_not univ (fun i=>a/2≤f i) f
  have hG : ∑ i∈G,f i≤B*G.card := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm B] using
      (Finset.sum_le_sum (s:=G) (fun i _=>hUpper i))
  have hK : ∑ i∈K,f i≤(a/2)*Fintype.card I := by
    have h := Finset.sum_le_sum (s:=K) (fun i hi=>(lt_of_not_ge (Finset.mem_filter.mp hi).2).le)
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_univ K) (by positivity : 0≤a/2)).trans_eq (mul_comm _ _))
  refine ⟨G,?_ ,fun i hi=>(Finset.mem_filter.mp hi).2⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<2*B)]
  linarith only [hSum,hPart,hG,hK]


variable {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [BorelSpace V] in
theorem many_factors_in_far_spectrum (ν : Measure V) [IsProbabilityMeasure ν] (L : I→V→L[ℝ] W)
    (ξ : W) (hξ : ξ≠0) {a B R t : ℝ} (ha : 0<a) (hB : 0<B)
    (hUpper : ∀ i,(Fintype.card I:ℝ)*‖(L i).adjoint ξ‖^2≤B*‖ξ‖^2)
    (hEnergy : a*‖ξ‖^2≤∑ i,‖(L i).adjoint ξ‖^2)
    (hScale : (Fintype.card I:ℝ)*R^2≤(a/2)*‖ξ‖^2)
    (hFourier : ∀ z : V,R≤‖z‖ → ‖fourier ν z‖≤t) :
    ∃ good : Finset I,a/(2*B)*Fintype.card I≤good.card ∧
      ∀ i∈good,‖fourier ν ((L i).adjoint ξ)‖≤t := by
  let T : ℝ := Fintype.card I
  let X := ‖ξ‖^2
  let f (i : I) := T*‖(L i).adjoint ξ‖^2/X
  have hX : 0<X := pow_pos (norm_pos_iff.mpr hξ) _
  have hUp (i : I) : f i≤B := (div_le_iff₀ hX).mpr (hUpper i)
  have hSum : a*T≤∑ i,f i := by
    simp only [f,←Finset.sum_div,←Finset.mul_sum]
    apply (le_div_iff₀ hX).mpr
    exact (show a*T*X=T*(a*X) by ring).le.trans
      (mul_le_mul_of_nonneg_left hEnergy (by positivity))
  obtain ⟨G,hGood,hEach⟩ := many_large_entries_of_energy f ha hB hUp hSum
  refine ⟨G,hGood,fun i hi=>hFourier _ ?_⟩
  haveI : Nonempty I := ⟨i⟩
  have hT : 0<T := Nat.cast_pos.mpr Fintype.card_pos
  have hM : R^2≤‖(L i).adjoint ξ‖^2 :=
    (le_of_mul_le_mul_left ((show T*R^2≤(a/2)*X from hScale).trans
      ((le_div_iff₀ hX).mp (hEach i hi))) hT)
  nlinarith only [hM,norm_nonneg ((L i).adjoint ξ)]

#print axioms many_factors_in_far_spectrum
#print axioms many_large_entries_of_energy
end PeakFlat.ManyFrequencyBlocks
