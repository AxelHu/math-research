import EntropySlopes.Observations

/-!
# Distribution and summability for general bounded observations

The real masses are the masses of dyadic cells for a genuine measure.
The bound on these cells is only an upper bound. No lower regularity
or uniform bound on the number of cells is used.
-/

open Finset MeasureTheory

noncomputable section

namespace EntropySlopes
namespace Observation

variable {Ω : Type*} [MeasurableSpace Ω] {d B : ℕ}
variable (X : Observation Ω d) (μ : Measure Ω) {s C δ : ℝ}

/-- Normalized mass of collisions of the sums of two level n labels. -/
def additive (s C : ℝ) (n : ℕ) :=
  energy (X.occupied n) (X.frequency μ n) * scale s C n

theorem additive_nonneg (hC : 0 < C) (s : ℝ) (n : ℕ) :
    0 ≤ X.additive μ s C n :=
  mul_nonneg (energy_nonneg _ _) (scale_pos s hC n).le

/-- Dyadic upper mass bound in the original scale. -/
def Frostman (s C : ℝ) : Prop :=
  ∀ n z, X.frequency μ n z ≤ C * (2:ℝ)^(-(s*n))

variable [IsFiniteMeasure μ]

theorem cell_bound (hC : 0 < C) (hf : X.Frostman μ s C) {m n : ℕ} (h : m ≤ n) :
    Cap (X.weights μ n) (dyad (X.corners n) m) (scale s C m) := by
  intro z
  rw [X.push_eq μ h]
  apply (mul_le_mul_of_nonneg_right (hf m z) (scale_pos s hC m).le).trans_eq
  rw [scale, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem additive_eq (s C : ℝ) {m n : ℕ} (h : m ≤ n) :
    cellEnergy (X.weights μ n) (dyad (X.corners n) m) (scale s C m) univ =
      X.additive μ s C m := by
  rw [cellEnergy,X.push_eq μ h,X.labels_eq h,additive]

theorem weak_third (ha : HasNoiseData d B)
    (hC : 0 < C) (hf : X.Frostman μ s C) (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ)
    {p : ℝ} (hp : 0 < p) (T : Finset ℕ) (hT : ∀ i ∈ T, p^3 ≤ X.additive μ s C i) :
    δ * p * T.card ≤ 888 * μ.real Set.univ * (budget d (B+9000))^2 := by
  let N := T.sup id
  have hn (i : ℕ) (hi : i ∈ T) : i ≤ N := le_sup (f := id) hi
  have hc (i : ℕ) (hi : i ≤ N) := X.cell_bound μ hC hf hi
  rw [← X.total μ N]
  apply large_levels (X.weights_nonneg μ N) hp hC hc (fun _ _ h => dyad_carries _ h)
    (ha.profile (X.corners N)) hδ hd hg T hn
  intro i hi
  rw [X.additive_eq μ _ _ (hn i hi)]
  exact hT i hi

/-- The full sum, including level zero. Summability is asserted
explicitly, since the real-valued tsum alone would not imply it. -/
theorem endpoint (ha : HasNoiseData d B)
    (hC : 0 < C) (hf : X.Frostman μ s C) (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ) :
    Summable (X.additive μ s C) ∧
    δ * (∑' i, X.additive μ s C i) ≤
      1332 * μ.real Set.univ ^ 3 * (budget d (B+9000))^2 := by
  have hnon := X.additive_nonneg μ hC s
  have hup (N : ℕ) : ∑ i ∈ range N, X.additive μ s C i ≤
      1332 * μ.real Set.univ ^ 3 * (budget d (B+9000))^2 / δ := by
    have hc (i : ℕ) (hi : i ≤ N) := X.cell_bound μ hC hf hi
    have h := ha.energy_sum (X.weights_nonneg μ N) hC hc hδ hd hg
    rw [X.total] at h
    have he : (∑ i ∈ range (N+1), X.additive μ s C i) =
        ∑ i ∈ range (N+1),
          cellEnergy (X.weights μ N) (dyad (X.corners N) i) (scale s C i) univ :=
      sum_congr rfl fun i hi => (X.additive_eq μ s C (Nat.le_of_lt_succ (mem_range.mp hi))).symm
    rw [← he,sum_range_succ] at h
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hnon N)) hδ.le) h
  have hs := summable_of_sum_range_le hnon hup
  refine ⟨hs,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hδ).mp (hs.tsum_le_of_sum_range_le hup)

end Observation
end EntropySlopes
