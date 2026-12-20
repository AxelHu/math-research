import DependentRotations.WeakLaw

/-!
# Independent repetitions with a final marginal

The random experiment is indexed by a finite tuple, including all
choices of cut positions. Coincident products keep every spelling.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset

variable {U V : Type*} [Fintype U] [Fintype V]

def tupleWeight (p : U → ℝ) (k : ℕ) (a : Fin k → U) : ℝ :=
  ∏ i, p (a i)

omit [Fintype U] in
theorem tupleWeight_cons (p : U → ℝ) {k : ℕ} (a : U × (Fin k → U)) :
    tupleWeight p (k+1) (Fin.consEquiv (fun _ => U) a) =
      pairWeight p (tupleWeight p k) a := by
  change (∏ i : Fin (k+1), p (Fin.cons (α := fun _ => U) a.1 a.2 i)) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

theorem Weights.copies {p : U → ℝ} (hp : Weights p) (k : ℕ) :
    Weights (tupleWeight p k) := by
  induction k with
  | zero =>
    constructor
    · intro a
      simp [tupleWeight]
    · simp [tupleWeight]
  | succ k ih =>
    refine ⟨fun a => prod_nonneg fun i _ => hp.nonneg (a i), ?_⟩
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => U)).sum_comp]
    simp only [tupleWeight_cons]
    exact (hp.pair ih).total

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tupleOp (T : U → E ≃ₗᵢ[ℝ] E) : (k : ℕ) → (Fin k → U) → E ≃ₗᵢ[ℝ] E
  | 0, _ => LinearIsometryEquiv.refl ℝ E
  | k+1, a => pairOp T (tupleOp T k) (a 0, fun i => a i.succ)

omit [Fintype U] in
theorem tupleOp_cons (T : U → E ≃ₗᵢ[ℝ] E) {k : ℕ} (a : U × (Fin k → U)) :
    tupleOp T (k+1) (Fin.consEquiv (fun _ => U) a) =
      pairOp T (tupleOp T k) a := by
  change tupleOp T (k+1) (Fin.cons a.1 a.2) = _
  rw [tupleOp]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem adjMean_copies (p : U → ℝ) (T : U → E ≃ₗᵢ[ℝ] E) (k : ℕ) (x : E) :
    adjMean (tupleWeight p k) (tupleOp T k) x = (adjMean p T)^[k] x := by
  induction k generalizing x with
  | zero =>
    simp [adjMean, tupleWeight, tupleOp]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← ih, ← adjMean_pair]
    unfold adjMean
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => U)).sum_comp]
    simp only [tupleWeight_cons, tupleOp_cons]

theorem adjMean_copies_pair (p : U → ℝ) (q : V → ℝ)
    (T : U → E ≃ₗᵢ[ℝ] E) (S : V → E ≃ₗᵢ[ℝ] E) (k : ℕ) (x : E) :
    adjMean (pairWeight (tupleWeight p k) q) (pairOp (tupleOp T k) S) x =
      adjMean q S ((adjMean p T)^[k] x) := by
  rw [adjMean_pair, adjMean_copies]

end DependentRotations.Mixing
