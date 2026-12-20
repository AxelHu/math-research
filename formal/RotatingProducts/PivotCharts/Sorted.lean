import RotatingProducts.PivotCharts.Pivot

/-! Reorder the diagonal without changing the matrix or the bounds.
This constructs the input used in RotatingProducts.uniform_quotient. -/

noncomputable section

namespace PivotCharts

open Matrix RotatingProducts

variable {K : Type*} [NormedField K] {n : ℕ}

/-- Sorting is a simultaneous permutation of the two internal axes. -/
theorem sorted (X : Factors K (Fin n)) {b : ℝ} (hb : X.Bounded b) :
    ∃ Y : Factors K (Fin n), Y.matrix = X.matrix ∧ Y.Bounded b ∧
      Antitone (fun i => ‖Y.d i‖) := by
  let f : Fin n → ℝᵒᵈ := fun i => OrderDual.toDual ‖X.d i‖
  let p := Tuple.sort f
  let r := Equiv.refl (Fin n)
  refine ⟨X.permute r r p, ?_, X.permute_bound hb r r p, ?_⟩
  · rw [Factors.permute_matrix]
    rfl
  · intro i j hij
    exact Tuple.monotone_sort f hij

/-- The determinant hypothesis is only needed to exclude zero pivots
in the final sorted chart. -/
theorem chart (G : Limit K) (A : Square K n) (ha : A.det ≠ 0) :
    ∃ X : Chart K n, X.matrix = A ∧ X.Bounded (G.cost n) := by
  obtain ⟨Y, hY, he⟩ := factor_all G n A
  obtain ⟨Z, hz, hb, hs⟩ := sorted Y hY
  have heq : Z.matrix = A := hz.trans he
  have hn : Z.matrix.det ≠ 0 := heq.symm ▸ ha
  let X : Chart K n :=
    ⟨Z.P, Z.P', Z.Q, Z.Q', Z.d, Z.pp', Z.p'p, Z.qq', Z.q'q, Z.nonzero hn, hs⟩
  exact ⟨X, heq, hb.P, hb.P', hb.Q, hb.Q'⟩

/-- Existence over every normed field, with a dimension-only bound. -/
theorem factorial_chart (A : Square K n) (ha : A.det ≠ 0) :
    ∃ X : Chart K n, X.matrix = A ∧ X.Bounded n.factorial :=
  chart (factorialLimit K) A ha

/-- Over an ultrametric field the four basis matrices have entries of
norm at most one. No completeness or local compactness is needed. -/
theorem unit_chart (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (A : Square K n) (ha : A.det ≠ 0) :
    ∃ X : Chart K n, X.matrix = A ∧ X.Bounded 1 :=
  chart (unitLimit ultra) A ha

end PivotCharts
