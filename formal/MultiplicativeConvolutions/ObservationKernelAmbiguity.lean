import MultiplicativeConvolutions.ActualGridEntropyComparison
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Bounded grid ambiguity under two linear maps with the same kernel.
A quotient-by-kernel factor map extends to the finite-dimensional
codomain; its operator norm is a bound in every grid scale. -/
noncomputable section
namespace MultiplicativeConvolutions.ObservationKernelAmbiguity

open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity
open MultiplicativeConvolutions.ActualGridEntropyComparison
open scoped Classical ENNReal BigOperators

theorem factor_from_ker_le {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (P : X→ₗ[ℝ] Y) (Q : X→ₗ[ℝ] Z)
    (h : LinearMap.ker Q≤LinearMap.ker P) :
    ∃ T : Z→ₗ[ℝ] Y,∀ x,P x=T (Q x) := by
  let π := (LinearMap.ker Q).liftQ P h
  let f := π.comp Q.quotKerEquivRange.symm.toLinearMap
  obtain ⟨T,hT⟩ := f.exists_extend
  refine ⟨T,fun x=>?_⟩
  have he := LinearMap.congr_fun hT (Q.rangeRestrict x)
  change T (Q x)=π (Q.quotKerEquivRange.symm (Q.rangeRestrict x)) at he
  have hx : Q.quotKerEquivRange.symm (Q.rangeRestrict x)=(LinearMap.ker Q).mkQ x := by
    apply Q.quotKerEquivRange.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [hx] at he
  exact he.symm

variable {X I J : Type*} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem observation_lists_from_fibers (F : X→I→ℝ) (G : X→J→ℝ) (D : ℕ) (r : ℝ)
    (u : I→ℝ) (v : J→ℝ)
    (h : ∀ x y,shiftedIndex r v (G x)=shiftedIndex r v (G y)→
      ∀ i,|r*F x i-r*F y i|≤D) :
    ∃ T : (J→ℤ)→Finset (I→ℤ), (∀ b,(T b).card≤(2*(D+1)+1)^(Fintype.card I)) ∧
      ∀ x,shiftedIndex r u (F x)∈T (shiftedIndex r v (G x)) := by
  let Obs (b : J→ℤ) := ∃ x,shiftedIndex r v (G x)=b
  let rep (b : J→ℤ) (h : Obs b) := h.choose
  let T b := if h : Obs b then candidates (D+1) (shiftedIndex r u (F (rep b h))) else ∅
  refine ⟨T,?_,?_⟩
  · intro b
    unfold T
    split
    · rw [candidates_card]
    · simp
  · intro x
    let b := shiftedIndex r v (G x)
    have hb : Obs b := ⟨x,rfl⟩
    let y := rep b hb
    have hy : shiftedIndex r v (G y)=b := hb.choose_spec
    have hNear := h x y hy.symm
    change shiftedIndex r u (F x)∈T b
    rw [show T b=candidates (D+1) (shiftedIndex r u (F y)) from dif_pos hb]
    have hD (i : I) : |1*(r*F x i+u i)-1*(r*F y i+u i)|≤D := by
      rw [show 1*(r*F x i+u i)-1*(r*F y i+u i)=r*F x i-r*F y i by ring]
      exact hNear i
    have H := gridIndex_mem_candidates 1 (fun i=>r*F x i+u i) (fun i=>r*F y i+u i) D hD
    have he (z : I→ℝ) : gridIndex 1 (fun i=>r*z i+u i)=shiftedIndex r u z := by
      funext i
      simp [gridIndex,shiftedIndex]
    rwa [he (F x),he (F y)] at H

theorem factor_controls_scaled_fibers {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (P : Z→ₗ[ℝ] (I→ℝ)) (Q : Z→ₗ[ℝ] (J→ℝ))
    (hk : LinearMap.ker Q≤LinearMap.ker P) :
    ∃ D : ℕ,∀ (r : ℝ) (v : J→ℝ) (x y : Z),shiftedIndex r v (Q x)=shiftedIndex r v (Q y)→
      ∀ i,|r*(P x) i-r*(P y) i|≤D := by
  obtain ⟨T,hT⟩ := factor_from_ker_le P Q hk
  let S := T.toContinuousLinearMap
  obtain ⟨D,Dh⟩ := exists_nat_gt ‖S‖
  refine ⟨D,fun r v x y hxy i=>?_⟩
  let z : J→ℝ := fun j=>r*(Q x) j-r*(Q y) j
  have hz : ‖z‖≤1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    simpa only [Real.norm_eq_abs,z] using (same_cell_implies_bound v (Q x) (Q y) hxy j).le
  have he : r*(P x) i-r*(P y) i=(S z) i := by
    rw [hT x,hT y]
    have hz' : z=r • Q x - r • Q y := rfl
    rw [hz',map_sub,map_smul,map_smul]
    rfl
  rw [he,←Real.norm_eq_abs]
  exact (norm_le_pi_norm (S z) i).trans <| (S.le_opNorm z).trans <|
    ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_one _)).trans Dh.le

end MultiplicativeConvolutions.ObservationKernelAmbiguity
