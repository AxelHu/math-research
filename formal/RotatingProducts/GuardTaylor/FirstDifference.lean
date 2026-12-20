import RotatingProducts.GuardTaylor.Branch
import RotatingProducts.GuardTaylor.Embeddings

/-! Quantitative selection from a single block. The estimate uses the
per-variable numerator degrees and does not depend on the number of
subsequent blocks or their degrees. -/

noncomputable section

namespace GuardTaylor

open Finset MvPolynomial Matrix

variable {σ K L F ι β : Type*} [Field K] [Field L] [Field F]
    [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    {N H D i₀ : ℕ} {ξ : σ → L}
    {A : ℕ → Matrix β β (MvPowerSeries σ L)}
    {Δ : ℕ → β → MvPowerSeries σ L}

theorem total_of_variable (p : MvPolynomial σ K) (h : ∀ i, p.degreeOf i ≤ H) :
    p.totalDegree ≤ Fintype.card σ * H := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le ?_
  intro d hd
  unfold Finsupp.sum
  calc
    _ ≤ ∑ _t ∈ d.support, H :=
      sum_le_sum fun t _ => (monomial_le_degreeOf t hd).trans (h t)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_univ _)

omit [Fintype σ] in
theorem Certificate.nonvanishing {z : MvPowerSeries σ L} (cert : Certificate ι ξ H z) :
    z ≠ 0 := by
  intro h
  have hn : Below (Fintype.card ι * H + 1) z := by rw [h]; exact below_zero
  exact (Nat.lt_succ_self _).not_ge (cert.order_bound hn)

/-- Starting from the first actual difference, choose a single Taylor
order, coefficient, block and state coordinate for every embedding.
The inverse matrices are specified by A. The multiplication table and
the cleared numerator of one initial state coordinate are enough. -/
theorem first_difference
    (t : BasisData ι K F ξ D) (a : ι → MvPolynomial σ K)
    (ha : a ≠ 0) (hH : ∀ i m, (a i).degreeOf m ≤ H)
    (hi : i₀ < N) (hfirst : ∀ i, i < i₀ → Δ i = 0)
    (r₀ : β) (p : MvPowerSeries σ L)
    (value : (∑ i, t.branch i * branchMap t.extend ξ (a i)) = (A i₀ *ᵥ Δ i₀) r₀ * p)
    (hinv : ∀ i, i < N → ∃ B, B * A i = 1) (hend : state A Δ N = 0) :
    Δ i₀ ≠ 0 ∧ ∃ d j r,
      Selected Δ N i₀ (Fintype.card ι * (Fintype.card σ * H + D)) d j ∧
      (∀ i, i ≤ N → ∀ b, Below (Finsupp.degree d) (state A Δ i b)) ∧
      (∀ i, i ≤ N → extract d (state A Δ) i = state (center A) (extract d Δ) i) ∧
      ∀ {E : Type*} [Field E] (φ : L →+* E),
        let B := fun i => (center A i).map φ
        let u := extract d (mapSeries φ Δ)
        Selected (mapSeries φ Δ) N i₀ (Fintype.card ι * (Fintype.card σ * H + D)) d j ∧
        state B u (j+1) = B j *ᵥ u j ∧
        state B u (j+1) r ≠ 0 ∧ state B u N = 0 := by
  let cert := t.certificate a ha (fun i => total_of_variable _ (hH i)) p value
  constructor
  · intro hz
    apply cert.nonvanishing
    rw [hz, mulVec_zero]
    rfl
  obtain ⟨d, j, sel⟩ := least_coefficient hi hfirst r₀ cert
  obtain ⟨hlo, heq, _⟩ := selected_recurrence sel hinv hend
  obtain ⟨r, hr⟩ := selected_coordinate sel hinv hend
  exact ⟨d, j, r, sel, hlo, heq, hr⟩

end GuardTaylor
