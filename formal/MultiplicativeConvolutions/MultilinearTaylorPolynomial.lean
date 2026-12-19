import MultiplicativeConvolutions.DirectionalTaylorRemainder
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-! Coordinate polynomial for the actual diagonal Taylor expression.
Every homogeneous component comes from the corresponding multilinear
derivative, and a nonzero symmetric derivative cannot have a zero
diagonal polynomial. -/
noncomputable section
namespace MultiplicativeConvolutions.MultilinearTaylorPolynomial
open Set Finset MvPolynomial
open MultiplicativeConvolutions.DirectionalTaylorRemainder

variable {I : Type*} [Fintype I] [DecidableEq I]

def axis (i : I) : I→ℝ := Pi.single i 1

theorem sum_axes (x : I→ℝ) : (∑ i,x i • axis i)=x := by
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp [axis]
  · intro i _ h
    simp [axis,Pi.single_eq_of_ne (Ne.symm h)]

def diagonalPoly {n : ℕ} (T : (I→ℝ) [×n]→L[ℝ] ℝ) : MvPolynomial I ℝ :=
  ∑ i : Fin n→I, MvPolynomial.C (T (fun j=>axis (i j))) * ∏ j,MvPolynomial.X (i j)

theorem eval_diagonalPoly {n : ℕ} (T : (I→ℝ) [×n]→L[ℝ] ℝ) (x : I→ℝ) :
    MvPolynomial.eval x (diagonalPoly T)=T (fun _=>x) := by
  classical
  simp only [diagonalPoly,map_sum,map_mul,map_prod,MvPolynomial.eval_C,MvPolynomial.eval_X]
  symm
  calc
    T (fun _=>x)=T (fun _=>∑ i,x i • axis i) := congrArg T (funext fun _=>(sum_axes x).symm)
    _ = ∑ i : Fin n→I,T (fun j=>x (i j) • axis (i j)) :=
      T.toMultilinearMap.map_sum (fun _ i=>x i • axis i)
    _ = _ := Finset.sum_congr rfl fun i _=>by
      change T.toMultilinearMap (fun j=>x (i j) • axis (i j))=_
      rw [T.toMultilinearMap.map_smul_univ,smul_eq_mul,mul_comm]
      rfl

theorem diagonalPoly_homogeneous {n : ℕ} (T : (I→ℝ) [×n]→L[ℝ] ℝ) :
    (diagonalPoly T).IsHomogeneous n := by
  unfold diagonalPoly
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.C_mul
  have H : (∏ j : Fin n,MvPolynomial.X (R:=ℝ) (i j)).IsHomogeneous (∑ _ : Fin n,1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ (fun j _=>MvPolynomial.isHomogeneous_X ℝ (i j))
  simpa using H

theorem symmetric_diagonal_poly_injective_zero {n : ℕ} (T : (I→ℝ) [×n]→L[ℝ] ℝ)
    (hSym : ∀ (v : Fin n→(I→ℝ)) (σ : Equiv.Perm (Fin n)),T (fun i=>v (σ i))=T v)
    (hZero : diagonalPoly T=0) : T=0 := by
  have H : (fun x : I→ℝ=>T (fun _=>x))=0 := by
    funext x
    rw [←eval_diagonalPoly,hZero,map_zero,Pi.zero_apply]
  ext v
  have h := T.iteratedFDeriv_comp_diagonal 0 v
  rw [H,iteratedFDeriv_zero] at h
  simp only [hSym,Finset.sum_const,nsmul_eq_mul] at h
  have pos : (0:ℝ)<(Fintype.card (Equiv.Perm (Fin n)):ℝ) := by exact_mod_cast Fintype.card_pos
  change T v=0
  exact (mul_eq_zero.mp h.symm).resolve_left pos.ne'

def taylorPoly (f : (I→ℝ)→ℝ) (M : ℕ) (x : I→ℝ) : MvPolynomial I ℝ :=
  ∑ n∈Finset.range (M+1),MvPolynomial.C ((n.factorial:ℝ)⁻¹) * diagonalPoly (iteratedFDeriv ℝ n f x)

theorem eval_taylorPoly (f : (I→ℝ)→ℝ) (M : ℕ) (x v : I→ℝ) :
    MvPolynomial.eval v (taylorPoly f M x)=taylorDiagonal f M x v := by
  simp only [taylorPoly,taylorDiagonal,map_sum,map_mul,MvPolynomial.eval_C,eval_diagonalPoly]


omit [Fintype I] [DecidableEq I] in
theorem homogeneous_component_of_homogeneous {P : MvPolynomial I ℝ} {k n : ℕ}
    (h : P.IsHomogeneous k) :
    homogeneousComponent n P=if k=n then P else 0 := by
  ext d
  rw [coeff_homogeneousComponent]
  by_cases e : k=n
  · subst k
    rw [if_pos rfl]
    by_cases hd : d.degree=n
    · rw [if_pos hd]
    · rw [if_neg hd,h.coeff_eq_zero hd]
  · rw [if_neg e,coeff_zero]
    by_cases hd : d.degree=n
    · rw [if_pos hd,h.coeff_eq_zero (hd.trans_ne (Ne.symm e))]
    · rw [if_neg hd]

theorem taylorPoly_component (f : (I→ℝ)→ℝ) (M : ℕ) (x : I→ℝ) (n : ℕ) (hn : n≤M) :
    homogeneousComponent n (taylorPoly f M x)=
      MvPolynomial.C ((n.factorial:ℝ)⁻¹)*diagonalPoly (iteratedFDeriv ℝ n f x) := by
  classical
  rw [taylorPoly,map_sum,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))]
  · rw [homogeneousComponent_C_mul,homogeneous_component_of_homogeneous (diagonalPoly_homogeneous _),if_pos rfl]
  · intro k _ hk
    rw [homogeneousComponent_C_mul,homogeneous_component_of_homogeneous (diagonalPoly_homogeneous _),
      if_neg hk,mul_zero]

theorem taylorPoly_ne_zero_of_jet (f : (I→ℝ)→ℝ) (h : AnalyticOn ℝ f Set.univ)
    {M n : ℕ} (x : I→ℝ) (hMN : n≤M) (hD : iteratedFDeriv ℝ n f x≠0) :
    taylorPoly f M x≠0 := by
  intro hz
  have H := taylorPoly_component f M x n hMN
  rw [hz,map_zero] at H
  have hnz : (MvPolynomial.C ((n.factorial:ℝ)⁻¹) : MvPolynomial I ℝ)≠0 := by
    exact MvPolynomial.C_ne_zero.mpr (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))
  have Hpoly := (mul_eq_zero.mp H.symm).resolve_left hnz
  exact hD (symmetric_diagonal_poly_injective_zero _ (fun v σ=>h.iteratedFDeriv_comp_perm v σ) Hpoly)

end MultiplicativeConvolutions.MultilinearTaylorPolynomial
