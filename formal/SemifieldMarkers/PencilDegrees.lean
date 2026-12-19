import SemifieldMarkers.Core
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace SemifieldMarkers.PencilDegrees

open Finset MvPolynomial
open scoped BigOperators Classical

variable {σ ι k : Type*} [Field k]

theorem det_homogeneous {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ k))
    (h : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous n := by
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro x _
  rw [← map_intCast (C : k →+* MvPolynomial σ k)]
  apply MvPolynomial.IsHomogeneous.C_mul
  simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i => M (x i) i) (fun _ => 1) (fun i _ => h (x i) i)

theorem det_degree {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ k))
    (h : ∀ i j, (M i j).totalDegree ≤ 1) : M.det.totalDegree ≤ n := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro x _
  rw [← map_intCast (C : k →+* MvPolynomial σ k)]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => h (x i) i)

theorem adjugate_degree {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial σ k))
    (h : ∀ i j, (M i j).totalDegree ≤ 1) (i j : Fin (n+1)) :
    (M.adjugate i j).totalDegree ≤ n := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hC : (-1 : MvPolynomial σ k) ^ (j+i : ℕ) = C ((-1:k)^(j+i : ℕ)) := by simp
  rw [hC]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact det_degree _ (fun i' j' => h (j.succAbove i') (i.succAbove j'))

/-- The determinant of the homogeneous linear pencil is prime under
the original evaluation and direction-count hypotheses. -/
theorem pencil_prime [Fintype k] [Fintype σ] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ k))
    (h : ∀ i j, (M i j).IsHomogeneous 1)
    (he : ∀ x : σ → k, ((eval x).mapMatrix M).det = 0 ↔ x=0)
    (hr : n < 2*Fintype.card σ) (hNZ : ∃ x : σ → k, x ≠ 0) : Prime M.det := by
  have ht (x : σ → k) : eval x M.det=0 ↔ x=0 := by
    rw [RingHom.map_det]
    exact he x
  obtain ⟨x,hx⟩ := hNZ
  have hn : M.det ≠ 0 := fun hz => hx ((ht x).mp (by rw [hz,map_zero]))
  exact SemifieldMarkers.anisotropic_prime (det_homogeneous M h) hn ht hr

/-- The numerator in Cramer's formula has degree at most n+1 for a
pencil of size n+1 and a linear right-hand side. -/
theorem cramer_degree {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) (MvPolynomial σ k))
    (b : Fin (n+1) → MvPolynomial σ k)
    (hM : ∀ i j, (M i j).totalDegree ≤ 1)
    (hB : ∀ i, (b i).totalDegree ≤ 1) (i : Fin (n+1)) :
    ((M.adjugate.mulVec b) i).totalDegree ≤ n+1 := by
  unfold Matrix.mulVec dotProduct
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (adjugate_degree M hM i j) (hB j))


variable [Fintype ι]

noncomputable def expMass (m : ι →₀ ℕ) : ℕ := ∑ i, m i

theorem mass_bound {P : MvPolynomial ι k} {e : ι →₀ ℕ} (h : e ∈ P.support) :
    expMass e ≤ P.totalDegree := by
  rw [expMass, ← Finsupp.sum_fintype e (fun _ a => a) (fun _ => rfl)]
  exact le_totalDegree h

noncomputable def clearCompose (P : MvPolynomial ι k) (N : ι → MvPolynomial σ k)
    (D : MvPolynomial σ k) (d : ℕ) : MvPolynomial σ k :=
  ∑ e ∈ P.support, C (P.coeff e) * D^(d-expMass e) * ∏ i, (N i)^(e i)

/-- Substituting n-bounded numerators and a common n-bounded
denominator into a degree-d polynomial costs at most dn after clearing. -/
theorem clear_compose_degree (P : MvPolynomial ι k) (N : ι → MvPolynomial σ k)
    (D : MvPolynomial σ k) (d n : ℕ)
    (hP : P.totalDegree ≤ d) (hD : D.totalDegree ≤ n)
    (hN : ∀ i, (N i).totalDegree ≤ n) :
    (clearCompose P N D d).totalDegree ≤ d*n := by
  unfold clearCompose
  apply totalDegree_finsetSum_le
  intro e he
  have hd := (mass_bound he).trans hP
  have hPow := (totalDegree_pow D (d-expMass e)).trans (Nat.mul_le_mul_left _ hD)
  have hProd : (∏ i, N i^(e i)).totalDegree ≤ expMass e*n := by
    apply (totalDegree_finset_prod _ _).trans
    rw [expMass,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hN i)))
  have hLeft : (C (P.coeff e) * D^(d-expMass e)).totalDegree ≤ (d-expMass e)*n :=
    (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using hPow)
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add hLeft hProd).trans_eq ?_)
  rw [← Nat.add_mul,Nat.sub_add_cancel hd]

theorem clear_compose_eval (P : MvPolynomial ι k) (N : ι → MvPolynomial σ k)
    (D : MvPolynomial σ k) (d : ℕ) (hP : P.totalDegree ≤ d) (x : σ → k)
    (hz : eval x D ≠ 0) :
    eval x (clearCompose P N D d) =
      (eval x D)^d * eval (fun i => eval x (N i) / eval x D) P := by
  rw [clearCompose,map_sum,eval_eq' (fun i : ι => eval x (N i) / eval x D) P,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [map_mul,eval_C,map_pow,map_prod]
  simp only [div_pow,Finset.prod_div_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  change P.coeff e * (eval x D)^(d-expMass e) * (∏ i, (eval x (N i))^(e i)) = _
  rw [pow_sub₀ _ hz ((mass_bound he).trans hP),div_eq_mul_inv]
  simp only [expMass]
  ring


/-- Evaluation of the adjugate numerator gives the actual solution of
the nonsingular linear system after division by the pencil determinant. -/
theorem cramer_eval {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ k))
    (b : Fin n → MvPolynomial σ k) (x : σ → k) (u : Fin n → k)
    (hD : eval x M.det ≠ 0)
    (hsol : (((eval x).mapMatrix M).mulVec u) = fun i => eval x (b i))
    (i : Fin n) :
    eval x ((M.adjugate.mulVec b) i) / eval x M.det = u i := by
  apply (div_eq_iff hD).2
  rw [RingHom.map_mulVec]
  change (((eval x).mapMatrix M.adjugate).mulVec (fun j => eval x (b j))) i = _
  rw [RingHom.map_adjugate,← hsol,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [RingHom.map_det]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring


theorem clear_homogeneous_independent (P : MvPolynomial ι k)
    (N : ι → MvPolynomial σ k) (D E : MvPolynomial σ k)
    (j : ℕ) (h : P.IsHomogeneous j) :
    clearCompose P N D j = clearCompose P N E j := by
  unfold clearCompose
  apply Finset.sum_congr rfl
  intro m hm
  have he : m.degree = j := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (Finsupp.mem_support_iff.mp hm)
  have he' : expMass m = j := by
    rw [expMass, ← Finsupp.sum_fintype m (fun _ a => a) (fun _ => rfl)]
    exact he
  rw [he',Nat.sub_self,pow_zero,pow_zero]

/-- If the pencil values of a homogeneous form could be written using
both denominators, the degree-minus-j numerator on the larger side
would have to vanish. This isolates the cancellation used in the
square argument from the construction of the rational identity. -/
theorem clear_homogeneous_cancellation [Fintype k] [Fintype σ]
    (P : MvPolynomial ι k) (N : ι → MvPolynomial σ k)
    (D E S : MvPolynomial σ k) {n j : ℕ} (hj : 0 < j)
    (hP : P.IsHomogeneous j)
    (hD : D.IsHomogeneous n) (hD0 : D ≠ 0) (hRoots : ∀ x, eval x D=0 ↔ x=0)
    (hn : n < 2*Fintype.card σ) (hn0 : 0 < n)
    (hE0 : E ≠ 0) (hE : E.totalDegree < n)
    (hN : ∀ i, (N i).totalDegree ≤ n-1)
    (he : E^j * clearCompose P N D j = D^j*S) :
    clearCompose P N D j = 0 := by
  have hdeg : (clearCompose P N D j).totalDegree < j*n := by
    rw [clear_homogeneous_independent P N D (1:MvPolynomial σ k) j hP]
    exact (clear_compose_degree P N 1 j (n-1) hP.totalDegree_le (by simp) hN).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by omega) hj)
  exact SemifieldMarkers.cancel_numerator hD hD0 hRoots hn hE0 hE hdeg he

end SemifieldMarkers.PencilDegrees
