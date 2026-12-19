import SharpChain.Average
import SharpChain.MeanRows
import SharpChain.Transfer

noncomputable section

namespace SharpChain

namespace Sample

open MeasureTheory
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [PartialOrder α] {μ : Measure α}
    [IsProbabilityMeasure μ]

theorem joint_mean (ho : MeasurableSet (orderedEvent α))
    (A k : ℝ) (N : ℕ) {c : ℝ}
    (h : ∀ u : Fin N → α, c ≤ (∑ i, ∑ j, jointCost A k (u i) (u j))
      + ∑ i, (-2*k*N) * atom μ (u i)) :
    c ≤ N*k + (N : ℝ) * (N-1) *
       (A * (μ.prod μ).real (crossings α) + k * (∫ x, atom μ x ∂μ)) +
       N * ((-2*k*N) * (∫ x, atom μ x ∂μ)) := by
  have hs (x y : α) : jointCost A k x y = jointCost A k y x := by
    rw [jointCost, jointCost, cmp_swap, eq_comm (a := x) (b := y)]
  have hd (x : α) : jointCost A k x x = k := by simp [jointCost, cmp_self, cell]
  have hi (x : α) : Integrable (jointCost A k x) μ :=
    ((cmp_integral ho μ x).1.const_mul A).add ((coincidence ho μ x).1.const_mul k)
  let g := fun x => A * degree μ x + k * atom μ x
  have hai := atom_integrable ho μ
  have hdi := (degree_integral ho μ).1
  have hg : Integrable g μ := (hdi.const_mul A).add (hai.const_mul k)
  have he (x : α) : (∫ y, jointCost A k x y ∂μ) = g x := by
    unfold jointCost g
    rw [integral_add ((cmp_integral ho μ x).1.const_mul A)
      ((coincidence ho μ x).1.const_mul k), integral_const_mul, integral_const_mul,
      (cmp_integral ho μ x).2, (coincidence ho μ x).2]
  have hb := lower_mean hs hd hi hg he N (hai.const_mul (-2*k*N)) h
  unfold g at hb
  rw [integral_add (hdi.const_mul A) (hai.const_mul k), integral_const_mul,
    integral_const_mul, integral_const_mul, (degree_integral ho μ).2] at hb
  exact hb

/-- The sample size is the square of the collision penalty. This makes both
errors in the normalized inequality at most a constant divided by the penalty. -/
theorem cancel_diagonal {A P D d m n k : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hD : 0 ≤ D) (hk : 0 < k) (hn : n = k^2)
    (h : n^2*m^2 - k*n*m^2*d - k*n^2*D ≤
        n*k + n*(n-1)*(A*P + k*D) + n*((-2*k*n)*D)) :
    k*(m^2 - A*P) ≤ 1 + m^2*d := by
  subst n
  apply le_of_mul_le_mul_left _ (pow_pos hk 3)
  linarith only [h, mul_nonneg (sq_nonneg k) (mul_nonneg hA hP),
    mul_nonneg (pow_pos hk 3).le hD]

theorem archimedean {a b : ℝ} (h : ∀ k : ℕ, 0 < k → (k : ℝ)*a ≤ b) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨k, hk⟩ := exists_nat_gt (max (b/a) (0 : ℝ))
  have hp : (0 : ℝ) < k := (le_max_right _ _).trans_lt hk
  have hl := (div_lt_iff₀ ha).mp ((le_max_left _ _).trans_lt hk)
  exact (not_le.mpr hl) (h k (by exact_mod_cast hp))

variable [OrderBot α] [OrderTop α] {r : α → ℕ}

/-- No measurable rank or measurable choice of a heaviest empirical chain
is required. -/
theorem sampled_bound (ho : MeasurableSet (orderedEvent α))
    (hr : RectRank r) (hd : 2 ≤ r ⊤) {m : ℝ} (hm : 0 ≤ m)
    (he : ∀ C : Finset α, LinearSet C → m ≤ 1 - ∑ z ∈ C, atom μ z) :
    m ^ 2 ≤ Path.sharp (r ⊤) * (μ.prod μ).real (crossings α) := by
  apply sub_nonpos.mp
  apply archimedean (b := 1 + m^2 * ((r ⊤ : ℝ) + 1))
  intro k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : ((↑(k^2) : ℝ)) = (k : ℝ)^2 := by norm_cast
  have hl := sample_lower hr hd hm hk'.le hn (atom_sum ho μ) he
  have hb := joint_mean ho (Path.sharp (r ⊤)) k (k^2) hl
  exact cancel_diagonal (Path.sharp_pos hd).le ENNReal.toReal_nonneg
    (integral_nonneg (atom_nonneg μ)) hk' hn hb

end Sample

end SharpChain
