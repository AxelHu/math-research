import MultiplicativeConvolutions.CoarseBitAgreement
import MultiplicativeConvolutions.ExchangeShiftGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Summing the coarse-bit information over all diagonal lattice
translations costs at most one bit per coordinate. -/
noncomputable section
namespace MultiplicativeConvolutions.CoarseShiftInformation
open MeasureTheory Set Filter
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FairBitCoarsenedInformation
open MultiplicativeConvolutions.ExchangeShiftGeometry
open MultiplicativeConvolutions.CoarseBitAgreement
open scoped Classical BigOperators ENNReal

variable {X J : Type*} [MeasurableSpace X] [Fintype J]

def shiftedCoarseLabel (q r : ℕ) (i : Fin q) (x : J→ℝ) : GridWord J r :=
  floorWord r (fun j=>x j+(i.val:ℝ)/q)

omit [Fintype J] in
theorem measurable_shiftedCoarseLabel (q r : ℕ) (i : Fin q) :
    Measurable (shiftedCoarseLabel (J:=J) q r i) :=
  (measurable_floorWord _).comp (measurable_pi_lambda _ fun j=>(measurable_pi_apply j).add measurable_const)

theorem clipped_bad_shift_card (q r : ℕ) (hq : 0<q) (x y : J→ℝ)
    (hClose : ∀ j,|x j-y j|<1/(q:ℝ)) :
    (Finset.univ.filter (fun i : Fin q=>shiftedCoarseLabel q r i x≠shiftedCoarseLabel q r i y)).card≤
      Fintype.card J := by
  apply (Finset.card_le_card (t:=Finset.univ.filter (fun i : Fin q=>shiftLabel q i x≠shiftLabel q i y)) ?_).trans
    (bad_diagonal_shift_card q hq x y hClose)
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,fun hEq=>?_⟩
  exact (Finset.mem_filter.mp hi).2 (funext fun j=>congrArg (clipCoordinate r) (congrFun hEq j))

set_option maxHeartbeats 1300000 in
theorem coarse_shift_information_total (Q : Measure X) [IsProbabilityMeasure Q]
    (q r : ℕ) (hq : 0<q) (x y : X→J→ℝ) (hx : Measurable x) (hy : Measurable y)
    (hClose : ∀ᵐ z ∂Q, ∀ j,|x z j-y z j|<1/(q:ℝ)) :
    ∑ i : Fin q,fairBitInformation (obsWeight Q (shiftedCoarseLabel q r i ∘ x))
      (obsWeight Q (shiftedCoarseLabel q r i ∘ y))≤(Fintype.card J:ℝ)*Real.log 2 := by
  let E (i : Fin q) : Set X := {z | shiftedCoarseLabel q r i (x z)≠shiftedCoarseLabel q r i (y z)}
  have hX (i : Fin q) : Measurable (shiftedCoarseLabel q r i ∘ x) :=
    (measurable_shiftedCoarseLabel q r i).comp hx
  have hY (i : Fin q) : Measurable (shiftedCoarseLabel q r i ∘ y) :=
    (measurable_shiftedCoarseLabel q r i).comp hy
  have hE (i : Fin q) : MeasurableSet (E i) := (measurableSet_eq_fun (hX i) (hY i)).compl
  let F (i : Fin q) : X→ℝ := (E i).indicator (fun _=>1)
  have hI (i : Fin q) : Integrable (F i) Q := (integrable_const 1).indicator (hE i)
  have hB : ∀ᵐ z ∂Q,(∑ i,F i z)≤(Fintype.card J:ℝ) := by
    filter_upwards [hClose] with z hz
    have hC := clipped_bad_shift_card q r hq (x z) (y z) hz
    unfold F
    simp only [indicator_apply,E,mem_setOf_eq,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hC
  have hS : ∑ i,Q.real (E i)≤(Fintype.card J:ℝ) := by
    have hI' : Integrable (fun z=>∑ i,F i z) Q := integrable_finset_sum _ (fun i _=>hI i)
    have hM := integral_mono_ae hI' (integrable_const (Fintype.card J:ℝ)) hB
    rw [integral_finset_sum _ (fun i _=>hI i)] at hM
    have hR (i : Fin q) : (∫ z,F i z ∂Q)=Q.real (E i) := by
      unfold F
      rw [integral_indicator_const _ (hE i), smul_eq_mul,mul_one]
    simp only [hR,integral_const,probReal_univ,one_smul] at hM
    exact hM
  calc
    _ ≤ ∑ i,Q.real (E i)*Real.log 2 := Finset.sum_le_sum fun i _=>
      actual_bit_information_le_shared_suffix_disagreement Q _ _ (hX i) (hY i)
    _ ≤ _ := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hS (Real.log_nonneg (by norm_num))

end MultiplicativeConvolutions.CoarseShiftInformation
