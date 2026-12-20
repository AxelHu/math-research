import DerivativeDecay.Taylor

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory

variable [MeasurableSpace X] {μ : Measure X} {I : Type*} [Fintype I]

namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} {m b t a η : ℝ}

variable {P : Partition μ I} {B C R r : ℝ}
  {Y K V : Type*} [Fintype Y] [Fintype K] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Nonempty J] [MeasurableSpace X] in
theorem preserves_bound (T : Block X J E) {D : ℝ} (hF : ∀ x, ‖F x‖ ≤ D)
    (n : ℕ) (x : X) : ‖T.twist^[n] F x‖ ≤ D := by
  induction n generalizing x with
  | zero => exact hF x
  | succ n ih =>
    rw [Function.iterate_succ_apply', twist]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, T.p x j * D := Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_of_nonneg (T.pos x j).le, LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_left (ih _) (T.pos x j).le
      _ = D := by rw [← Finset.sum_mul, T.total, one_mul]

omit [Nonempty J] [Fintype I] in
theorem linear_test (hA : 0 ≤ a) (he : 0 ≤ e) (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hp : ∀ x j, 2 * η ≤ T.p x j * a ^ 2)
    (data : ∀ i, T.LinearTests (P.cell i) Y K V B C)
    (charts : ∀ i, Charts (data i) R)
    (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hsize : ∀ i y, R * ‖(data i).displacement y‖ ^ 2 ≤ r)
    (hbudget : (Fintype.card K : ℝ) * (C * (4 * a + 4 * (5 * e) * (1 + a) + r)) ^ 2 <
      B ^ 2 / 4) :
    T.Test P e a η where
  error := hA
  loss := hη
  floor := hp
  gap := fun i => (charts i).detects hR (hsize i) (by positivity) hr hbudget

variable {J₀ : Type*} [Fintype J₀]

/-- Sup norm estimate for the original operator, including the remaining
steps after taking complete blocks. The geometric hypotheses refer only
to weights, the matrix fields, their ordinary first and second derivatives
and finite linear algebra. -/
theorem derivative_decay [IsProbabilityMeasure μ]
    (T₀ : Block X J₀ E) {N : ℕ} (hblock : T.twist = T₀.twist^[N + 1])
    (P₀ : T.Stationary μ) (W : T.Regular s A L e)
    (D : Stopping s P L η m b t)
    (ha : 0 ≤ a) (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hp : ∀ x j, 2 * η ≤ T.p x j * a ^ 2)
    (data : ∀ i, T.LinearTests (P.cell i) Y K V B C)
    (charts : ∀ i, Charts (data i) R)
    (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hsize : ∀ i y, R * ‖(data i).displacement y‖ ^ 2 ≤ r)
    (hbudget : (Fintype.card K : ℝ) * (C * (4 * a + 4 * (5 * e) * (1 + a) + r)) ^ 2 <
      B ^ 2 / 4)
    (U : X → E ≃ₗᵢ[ℝ] E)
    (hU : ∀ x y (v : E), s.d x y ≤ 1 →
      ‖U x v - U y v‖ ≤ L * s.d x y * ‖v‖)
    {q : E} (hq : ‖q‖ ≤ 1) (n : ℕ) (x : X) :
    ‖T₀.twist^[n] (fun z => U z q) x‖ ≤
      Real.sqrt ((1 + A) ^ 2 * (1 - b * (t / 25)) ^ (n / (N + 1)) / m) ∧
    1 - b * (t / 25) ∈ Set.Ico (0 : ℝ) 1 := by
  have test := linear_test ha W.small.1 hη hp data charts hR hr hsize hbudget
  have estimate (z : X) := outer_decay P₀ W D test U hU hq (n / (N + 1)) z
  have bound (z : X) :
      ‖T.twist^[n / (N + 1)] (fun z => U z q) z‖ ≤
        Real.sqrt ((1 + A) ^ 2 * (1 - b * (t / 25)) ^ (n / (N + 1)) / m) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ D.floor, mul_comm]
    exact estimate z
  refine ⟨?_, D.rate⟩
  have step := T₀.preserves_bound bound (n % (N + 1)) x
  rw [hblock, ← Function.iterate_mul, ← Function.iterate_add_apply,
    Nat.mod_add_div] at step
  exact step

end Block

end
end DerivativeDecay
