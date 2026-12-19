import PeakFlat.NormalizedSimilarityFamily
import PeakFlat.UniformStrongBlockCount
import Mathlib.Tactic

/-! Concrete normalized product arrays have uniform lower and upper
adjoint energy, and the exact strong-block ratio. -/
noncomputable section
namespace PeakFlat.NormalizedFamilyEnergy
open Module Finset Set NormalizedSimilarityFamily UniformStrongBlockCount

variable {V W I : Type*} [Fintype I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W] [CompleteSpace W]

omit [Fintype I] [Nonempty I] [FiniteDimensional ℝ W] [Nontrivial W] in
theorem family_strong_ratio (B : I→V→L[ℝ] W) {a : ℝ} {m : ℕ}
    (X : Family (V:=V) (I:=I) a m) (j : Fin m) (i : I) (y : W) :
    (a/Real.sqrt (m:ℝ))*‖(B i).adjoint y‖≤‖(array B X ⟨j,i⟩).adjoint y‖ := by
  rw [array_adjoint_norm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (X ⟨j,i⟩).scale_mem.1 (by positivity)) (norm_nonneg _)

theorem family_uniform_energy (B : I→V→L[ℝ] W) {a : ℝ} (ha : 0<a)
    (hB : ∀ y≠0,∃ i,(B i).adjoint y≠0) :
    ∃ D>0,∃ E₁>0,∃ E₂>0,∀ m : ℕ,0<m → ∀ X : Family (V:=V) (I:=I) a m,
      (∀ j,‖array B X j‖≤D/Real.sqrt (m:ℝ)) ∧ ∀ y : W,
      E₁*‖y‖^2≤∑ j,‖(array B X j).adjoint y‖^2 ∧
      ∑ j,‖(array B X j).adjoint y‖^2≤E₂*‖y‖^2 := by
  classical
  let D := 1+∑ i,‖B i‖
  have hD : 0<D := by dsimp only [D]; positivity
  obtain ⟨c,hc,hcB⟩ := uniform_many_large_blocks (fun i=>(B i).adjoint) 1
    (fun y hy=>by
      obtain ⟨i,hi⟩ := hB y hy
      exact ⟨{i},by simp,fun j hj=>by simpa only [mem_singleton.mp hj] using hi⟩)
  let E₁ := (a*c)^2
  let E₂ := (Fintype.card I:ℝ)*D^2
  have hE₁ : 0<E₁ := by dsimp only [E₁]; positivity
  have hE₂ : 0<E₂ := by dsimp only [E₂]; positivity
  refine ⟨D,hD,E₁,hE₁,E₂,hE₂,fun m hm X=>?_⟩
  let S := Real.sqrt (m:ℝ)
  have hS : 0<S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hSq : S^2=(m:ℝ) := Real.sq_sqrt (by positivity)
  have hOp (j : index (I:=I) m) : ‖array B X j‖≤D/S :=
    (array_slot_norm_upper B ha.le X j).trans (div_le_div_of_nonneg_right
      ((Finset.single_le_sum (fun _ _=>norm_nonneg _) (mem_univ j.2)).trans
        (le_add_of_nonneg_left zero_le_one)) hS.le)
  refine ⟨hOp,fun y=>?_⟩
  obtain ⟨G,hG,hAll⟩ := hcB y
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hG
  let Z (j : Fin m) (i : I) := ‖(array B X ⟨j,i⟩).adjoint y‖^2
  have hLower (j : Fin m) : ((a/S)*(c*‖y‖))^2≤∑ l : I,Z j l := by
    have H := (mul_le_mul_of_nonneg_left (hAll i hi) (div_nonneg ha.le hS.le)).trans
      (family_strong_ratio B X j i y)
    exact (pow_le_pow_left₀ (by positivity) H 2).trans (Finset.single_le_sum
      (fun l _=>sq_nonneg ‖(array B X ⟨j,l⟩).adjoint y‖) (mem_univ i))
  have hUpper (j : Fin m) : ∑ l : I,Z j l≤(Fintype.card I:ℝ)*((D/S)*‖y‖)^2 := by
    have HH (l : I) : ‖(array B X ⟨j,l⟩).adjoint y‖≤(D/S)*‖y‖ := by
      have H := (array B X ⟨j,l⟩).adjoint.le_opNorm y
      rw [LinearIsometryEquiv.norm_map] at H
      exact H.trans (mul_le_mul_of_nonneg_right (hOp ⟨j,l⟩) (norm_nonneg _))
    calc
      _ ≤ ∑ _ : I,((D/S)*‖y‖)^2 :=
        Finset.sum_le_sum fun l _=>pow_le_pow_left₀ (norm_nonneg _) (HH l) 2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have heLo : (m:ℝ)*((a/S)*(c*‖y‖))^2=E₁*‖y‖^2 := by
    rw [mul_pow,div_pow,hSq]
    dsimp only [E₁]
    field_simp
  have heHi : (m:ℝ)*((Fintype.card I:ℝ)*((D/S)*‖y‖)^2)=E₂*‖y‖^2 := by
    rw [mul_pow,div_pow,hSq]
    dsimp only [E₂]
    field_simp
  change E₁*‖y‖^2≤∑ j : (Σ _ : Fin m,I),_ ∧ ∑ j : (Σ _ : Fin m,I),_ ≤ E₂*‖y‖^2
  rw [Fintype.sum_sigma]
  change E₁*‖y‖^2≤∑ j : Fin m,∑ l : I,Z j l ∧ ∑ j : Fin m,∑ l : I,Z j l≤E₂*‖y‖^2
  constructor
  · have H : ∑ _ : Fin m,((a/S)*(c*‖y‖))^2≤∑ j : Fin m,∑ l : I,Z j l :=
      Finset.sum_le_sum (fun j _=>hLower j)
    rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,heLo] at H
  · have H : ∑ j : Fin m,∑ l : I,Z j l≤∑ _ : Fin m,(Fintype.card I:ℝ)*((D/S)*‖y‖)^2 :=
      Finset.sum_le_sum (fun j _=>hUpper j)
    rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,heHi] at H

#print axioms family_uniform_energy
end PeakFlat.NormalizedFamilyEnergy
