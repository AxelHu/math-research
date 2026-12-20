import RotatingProducts.PivotCharts.Border

/-! Bounds for inverse basis entries in the bordering step. -/

noncomputable section

namespace PivotCharts

open Finset Matrix

variable {K : Type*} [NormedField K] {n : ℕ}

/-- Bounds at successive dimensions, depending only on the norm's
triangle inequality. -/
structure Limit (K : Type*) [NormedField K] where
  cost : ℕ → ℝ
  one : ∀ n, 1 ≤ cost n
  step : ∀ n, cost n ≤ cost (n+1)
  sum : ∀ n, ∀ v : Fin n → K, (∀ i, ‖v i‖ ≤ cost n) → ‖∑ i, v i‖ ≤ cost (n+1)

/-- An explicit bound valid for every normed field. -/
def factorialLimit (K : Type*) [NormedField K] : Limit K where
  cost n := n.factorial
  one n := by exact_mod_cast Nat.factorial_pos n
  step n := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  sum n v hv := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, (n.factorial : ℝ) := sum_le_sum fun i _ => hv i
      _ = (n : ℝ) * (n.factorial : ℝ) := by simp
      _ ≤ ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by simp) (Nat.cast_nonneg _)

/-- Under the strong triangle inequality every basis and inverse basis
has entries in the unit ball. -/
def unitLimit (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖) : Limit K where
  cost _ := 1
  one _ := le_rfl
  step _ := le_rfl
  sum n v hv := by
    suffices ∀ s : Finset (Fin n), ‖∑ i ∈ s, v i‖ ≤ 1 from this univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (ultra _ _).trans (max_le (hv _) ih)

variable {ι κ ρ τ : Type*} {b : ℝ}

def Bound (b : ℝ) (M : Matrix ι κ K) := ∀ i j, ‖M i j‖ ≤ b

theorem Bound.raise {A : Matrix ι κ K} {c : ℝ} (h : Bound b A) (hbc : b ≤ c) :
    Bound c A := fun i j => (h i j).trans hbc

theorem Bound.zero (hb : 1 ≤ b) : Bound b (0 : Matrix ι κ K) := by
  intro i j
  rw [Matrix.zero_apply, norm_zero]
  exact zero_le_one.trans hb

theorem Bound.one [DecidableEq ι] (hb : 1 ≤ b) : Bound b (1 : Matrix ι ι K) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · simpa using hb
  · simpa using (zero_le_one.trans hb)

theorem Bound.blocks {A : Matrix ι κ K} {B : Matrix ι ρ K} {C : Matrix τ κ K}
    {D : Matrix τ ρ K} (hA : Bound b A) (hB : Bound b B) (hC : Bound b C)
    (hD : Bound b D) : Bound b (fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact hA _ _
  · exact hB _ _
  · exact hC _ _
  · exact hD _ _

theorem Bound.neg {M : Matrix ι κ K} (h : Bound b M) : Bound b (-M) := by
  intro i j
  rw [Matrix.neg_apply, norm_neg]
  exact h _ _

theorem bound_product (L : Limit K) {A : Matrix ι (Fin n) K} {B : Matrix (Fin n) κ K}
    (h : ∀ i j k, ‖A i k‖ * ‖B k j‖ ≤ L.cost n) :
    Bound (L.cost (n+1)) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply L.sum
  intro k
  rw [norm_mul]
  exact h _ _ _

theorem border_bound (G : Limit K) {X : Factors K (Fin n)} (hX : X.Bounded (G.cost n))
    {U : Matrix (Fin n) (Fin 1) K} (hU : Bound 1 U)
    {L : Matrix (Fin 1) (Fin n) K} (hL : Bound 1 L) (a : K) :
    (X.border U L a).Bounded (G.cost (n+1)) := by
  have hp : Bound (G.cost (n+1)) (L * X.P) :=
    bound_product G fun i j k => (mul_le_of_le_one_left (norm_nonneg _) (hL i k)).trans
      (hX.P k j)
  have hq : Bound (G.cost (n+1)) (X.Q' * U) :=
    bound_product G fun i j k => (mul_le_of_le_one_right (norm_nonneg _) (hU k j)).trans
      (hX.Q' i k)
  have hone := G.one (n+1)
  exact ⟨Bound.blocks (Bound.raise hX.P (G.step n)) (Bound.zero hone) hp.neg (Bound.one hone),
    Bound.blocks (Bound.raise hX.P' (G.step n)) (Bound.zero hone) (hL.raise hone) (Bound.one hone),
    Bound.blocks (Bound.raise hX.Q (G.step n)) (hU.raise hone) (Bound.zero hone) (Bound.one hone),
    Bound.blocks (Bound.raise hX.Q' (G.step n)) hq.neg (Bound.zero hone) (Bound.one hone)⟩

end PivotCharts
