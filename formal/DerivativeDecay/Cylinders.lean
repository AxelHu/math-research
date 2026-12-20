import DerivativeDecay.Tree

namespace DerivativeDecay.Tree

noncomputable section

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {s : Scale X} {L η t p ρ a B u : ℝ} {k J : ℕ}

/-- Choose the depth within each parent and the damping factor,
independently of the initial radius B and the cutoff depth k. -/
theorem child_parameters (hL : 0 ≤ L) (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    (hu : 0 < u) (hρ : ρ < 1) (ha : 0 < a) :
    ∃ (j : ℕ) (d : ℝ), (4 + 6 * (L + 3)) * (ρ ^ j * u) ≤ η / 2 ∧
      d ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ d ≤ η / 2 ∧ d ≤ a ^ j * (a * u) := by
  have h : 0 < 4 + 6 * (L + 3) := by linarith
  have hpos := hη.1
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < η / 2 / (4 + 6 * (L + 3)) / u) hρ
  refine ⟨j, min (η / 2) (a ^ j * (a * u)), ?_, ⟨by positivity, ?_⟩,
    min_le_left _ _, min_le_right _ _⟩
  · rw [mul_comm]
    exact ((lt_div_iff₀ h).mp ((lt_div_iff₀ hu).mp hj)).le
  · exact (min_le_left _ _).trans (by linarith [hη.2])

theorem exists_depth (hu : 0 < u) (hB : 0 < B) (hρ : ρ < 1) :
    ∃ k : ℕ, ρ ^ k * B ≤ u := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hu hB) hρ
  exact ⟨k, ((lt_div_iff₀ hB).mp hk).le⟩

variable (R : Tree μ s p ρ a B) (cut : ρ ^ k * B ≤ u)

/-- First crossings produce exactly the finite partition and subcells
needed by the decay argument. -/
theorem stopping (hu : u ≤ B) (hu' : u ≤ 1) (hL : 0 ≤ L)
    (hJ : (4 + 6 * (L + 3)) * (ρ ^ J * u) ≤ η / 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ht' : t ≤ η / 2)
    (ht'' : t ≤ a ^ J * (a * u)) :
    Block.Stopping s (R.partition cut) L η (p ^ k) (p ^ J) t := by
  refine ⟨pow_pos R.prob.1 k, ?_, ?_, ⟨pow_pos R.prob.1 J,
    pow_le_one₀ R.prob.1.le R.prob.2⟩, ht, ht', ?_⟩
  · rintro ⟨_, x, rfl⟩
    exact R.parent_mass cut x
  · rintro ⟨_, z, rfl⟩ x (hx : x ∈ R.parent cut z) y (hy : y ∈ R.parent cut z)
    rw [← R.parent_eq cut hx] at hy
    exact (R.near x _ y hy).trans ((R.hit cut x).trans hu')
  · rintro ⟨_, z, rfl⟩ x (hx : x ∈ R.parent cut z)
    let l := R.depth cut x
    refine ⟨R.cyl x (l + J), R.measurable _ _, ?_, ?_, ?_, ?_⟩
    · change _ ⊆ R.parent cut z
      rw [← R.parent_eq cut hx]
      exact R.nested x (Nat.le_add_right l J)
    · change p ^ J * μ.real (R.parent cut z) ≤ _
      rw [← R.parent_eq cut hx]
      exact (R.deeper x l J).1
    · intro y hy
      have hd := (R.near _ _ y hy).trans (((R.deeper x l J).2.2).trans
        (mul_le_mul_of_nonneg_left (R.hit cut x) (pow_nonneg R.shrink.1.le J)))
      exact (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 4 + 6 * (L + 3))).trans hJ
    · intro w hw y hy
      obtain ⟨he, hr⟩ := R.same x (l + J) y hy
      rw [← he] at hw
      rw [s.symm]
      have hrad := R.far _ _ w hw
      rw [hr] at hrad
      exact ht''.trans ((mul_le_mul_of_nonneg_left (R.hit_lower cut hu x)
        (pow_nonneg R.lower.1.le J)).trans (((R.deeper x l J).2.1).trans hrad))

end
end DerivativeDecay.Tree
