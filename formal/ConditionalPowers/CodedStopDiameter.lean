import ConditionalPowers.TransferStops
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal
namespace ConditionalPowers.CodedStopDiameter
open OrdinaryStop TransferStops

variable {A E : Type*} [PseudoMetricSpace E]

/-- Exponential contraction for all addresses with the indicated genuine
prefix, not just at the padded length used to enumerate stops. -/
theorem prefix_diameter (d : A→ℝ) (code : (ℕ→A)→E) (C : ℝ)
    (hdiam : ∀ x y, dist (code x) (code y) ≤ C)
    (hstep : ∀ x y : ℕ→A, x 0=y 0 → dist (code x) (code y) ≤
      Real.exp (-d (x 0))*dist (code (fun j=>x (j+1))) (code (fun j=>y (j+1))))
    (n : ℕ) (x y : ℕ→A) (h : ∀ j<n,x j=y j) :
    dist (code x) (code y) ≤ C*Real.exp (-elapsed d x n) := by
  induction n generalizing x y with
  | zero => simpa [elapsed] using hdiam x y
  | succ n ih =>
    have ht := ih (fun j=>x (j+1)) (fun j=>y (j+1)) (fun j hj=>h (j+1) (by omega))
    have he : elapsed d x (n+1) = d (x 0)+elapsed d (fun j=>x (j+1)) n := by
      simp only [elapsed,Finset.sum_range_succ',add_comm]
    refine (hstep x y (h 0 (by omega))).trans ((mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)).trans_eq ?_)
    rw [he,neg_add,Real.exp_add];ring

theorem stopped (d : A→ℝ) (code : (ℕ→A)→E) (C : ℝ) (hC : 0≤C)
    (hdiam : ∀ x y, dist (code x) (code y) ≤ C)
    (hstep : ∀ x y : ℕ→A, x 0=y 0 → dist (code x) (code y) ≤
      Real.exp (-d (x 0))*dist (code (fun j=>x (j+1))) (code (fun j=>y (j+1))))
    (t : ℝ) (N : ℕ) (hN : ∀ x,t≤elapsed d x N) (pad : A) (x y : ℕ→A)
    (h : stoppedWord d t N hN pad x=stoppedWord d t N hN pad y) :
    dist (code x) (code y) ≤ C*Real.exp (-t) := by
  have he : y∈stoppedWord d t N hN pad ⁻¹' {stoppedWord d t N hN pad x} := h.symm
  rw [stop_fiber] at he
  have hpre := prefix_diameter d code C hdiam hstep (cutIndex d t N hN x) x y (fun j hj=>(he ⟨j,hj⟩).symm)
  exact hpre.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (cutIndex_hits _ _ _ _ _))) hC)

/-- A Lipschitz readout on the compact product coding set inherits the
exponential cylinder diameter simultaneously on every arm. -/
theorem product {I : Type*} [Fintype I] {B : I→Type*} {T : I→Type*}
    [∀ i,PseudoMetricSpace (T i)] {X : Type*} [PseudoMetricSpace X]
    (d : ∀ i,B i→ℝ) (code : ∀ i,(ℕ→B i)→T i) (C : ℝ) (hC : 0≤C)
    (hdiam : ∀ i x y, dist (code i x) (code i y) ≤ C)
    (hstep : ∀ i (x y : ℕ→B i), x 0=y 0 → dist (code i x) (code i y) ≤
      Real.exp (-d i (x 0))*dist (code i (fun j=>x (j+1))) (code i (fun j=>y (j+1))))
    (G : (∀ i,T i) → X) (L : ℝ≥0) (hG : ∀ x y : Addr B,
      dist (G (fun i=>code i (x i))) (G (fun i=>code i (y i))) ≤ (L:ℝ)*dist (fun i=>code i (x i)) (fun i=>code i (y i)))
    (t : ℝ) (N : I→ℕ) (hN : ∀ i x,t≤elapsed (d i) x (N i)) (pad : ∀ i,B i)
    (x y : Addr B) (h : read d (fun _=>t) N hN pad x = read d (fun _=>t) N hN pad y) :
    dist (G (fun i=>code i (x i))) (G (fun i=>code i (y i))) ≤ ((L:ℝ)*C)*Real.exp (-t) := by
  have H : dist (fun i=>code i (x i)) (fun i=>code i (y i)) ≤ C*Real.exp (-t) :=
    (dist_pi_le_iff (mul_nonneg hC (Real.exp_nonneg _))).mpr fun i=>
      stopped (d i) (code i) C hC (hdiam i) (hstep i) t (N i) (hN i) (pad i) (x i) (y i) (congrFun h i)
  exact (hG x y).trans ((mul_le_mul_of_nonneg_left H L.property).trans_eq (mul_assoc _ _ _).symm)

#print axioms product
end ConditionalPowers.CodedStopDiameter
