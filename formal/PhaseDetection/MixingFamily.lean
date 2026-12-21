import PhaseDetection.Mixing

/-!
# Recovering a family from pairwise mixtures

There is no finiteness assumption on the indexing family. Zero entries,
including the case of an identically zero family, are permitted.
-/

namespace PhaseDetection.Mixing

variable {A F : Type*} [Field F]

private theorem common_scale {a c : A → F} (hz : ∀ i, a i = 0 ↔ c i = 0)
    (cross : ∀ i j, a i * c j = a j * c i) :
    ∃ u : F, u ≠ 0 ∧ ∀ i, c i = u * a i := by
  by_cases active : ∃ i, a i ≠ 0
  · obtain ⟨i, hi⟩ := active
    have hc : c i ≠ 0 := mt (hz i).mpr hi
    refine ⟨c i / a i, div_ne_zero hc hi, ?_⟩
    intro j
    apply mul_right_cancel₀ hi
    rw [mul_right_comm _ (a j), div_mul_cancel₀ _ hi, mul_comm (c j), cross, mul_comm (a j)]
  · push Not at active
    exact ⟨1, one_ne_zero, fun i => by rw [active i, (hz i).mp (active i), mul_zero]⟩

variable [Fintype F]

/-- All pairwise quadratic-character tests determine the family up to a
single nonzero square multiplier. -/
theorem quadraticChar_family_iff [DecidableEq F] (hF : ringChar F ≠ 2) (a c : A → F) :
    (∀ i j (t : F), quadraticChar F (a i + a j * t^2) =
      quadraticChar F (c i + c j * t^2)) ↔
    ∃ u : F, u ≠ 0 ∧ ∀ i, c i = u^2 * a i := by
  constructor
  · intro h
    have endpoint (i : A) : quadraticChar F (a i) = quadraticChar F (c i) := by
      simpa using h i i 0
    have hz (i : A) : a i = 0 ↔ c i = 0 := by
      rw [← quadraticChar_eq_zero_iff, endpoint, quadraticChar_eq_zero_iff]
    obtain ⟨r, hr, scale⟩ := common_scale hz (fun i j => quadraticChar_rigidity hF (h i j))
    by_cases active : ∃ i, a i ≠ 0
    · obtain ⟨i, hi⟩ := active
      have hchar : quadraticChar F r = 1 := by
        apply mul_right_cancel₀ (show quadraticChar F (a i) ≠ 0 by
          exact mt quadraticChar_eq_zero_iff.mp hi)
        rw [← map_mul, ← scale, one_mul, endpoint]
      obtain ⟨u, hu⟩ := (quadraticChar_one_iff_isSquare hr).mp hchar
      have hu0 : u ≠ 0 := by
        intro he
        exact hr (by rw [hu, he, mul_zero])
      exact ⟨u, hu0, fun i => by rw [scale, hu, sq]⟩
    · push Not at active
      exact ⟨1, one_ne_zero, fun i => by rw [scale, active i, mul_zero, mul_zero]⟩
  · rintro ⟨u, hu, scale⟩ i j t
    rw [scale i, scale j, mul_assoc (u^2), ← mul_add, map_mul, quadraticChar_sq_one' hu, one_mul]

/-- With only zero tests, repeating the second coordinate twice recovers
the family up to a single nonzero multiplier. -/
theorem zero_family_iff (a c : A → F) :
    (∀ i j (s t : F), a i + a j * s^2 + a j * t^2 = 0 ↔
      c i + c j * s^2 + c j * t^2 = 0) ↔
    ∃ u : F, u ≠ 0 ∧ ∀ i, c i = u * a i := by
  constructor
  · intro h
    have hz (i : A) : a i = 0 ↔ c i = 0 := by simpa using h i i 0 0
    apply common_scale hz
    intro i j
    by_cases hj : a j = 0
    · rw [hj, (hz j).mp hj, mul_zero, zero_mul]
    · exact zero_rigidity hj (h i j)
  · rintro ⟨u, hu, scale⟩ i j s t
    rw [scale i, scale j, mul_assoc u _ (s^2), mul_assoc u _ (t^2), ← mul_add, ← mul_add,
      mul_eq_zero, or_iff_right hu]

end PhaseDetection.Mixing
