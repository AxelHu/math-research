import CoordinateLaws.Extraction

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

def scoreInfinity (c d : ι → ℕ) : ℝ :=
  log (mass d) - log (mass c) - entropy d

theorem scoreInfinity_eq (c d : ι → ℕ) :
    scoreInfinity c d = meanLog d - log (mass c) := by
  unfold scoreInfinity entropy
  ring

/-- At infinite order the most frequent fibre gives an exact maximizer. -/
theorem extract_infinity [Nonempty ι] {c : ι → ℕ} (hc : ∀ i, 0 < c i) :
    ∃ j, (∀ i, c i ≤ c j) ∧
      (∀ d : ι → ℕ, 0 < mass d → (∀ i, d i ≤ c i) →
        scoreInfinity c d ≤ log ((c j : ℝ) / mass c)) ∧
      ∃ d : ι → ℕ, 0 < mass d ∧ (∀ i, d i ≤ c i) ∧
        scoreInfinity c d = log ((c j : ℝ) / mass c) := by
  classical
  obtain ⟨j, _, hj⟩ := exists_max_image univ c univ_nonempty
  have hpos : 0 < (c j : ℝ) := by exact_mod_cast hc j
  have hm := mass_pos (hc j)
  refine ⟨j, fun i => hj i (mem_univ i), ?_, ?_⟩
  · intro d hd hdc
    rw [scoreInfinity_eq, log_div hpos.ne' hm.ne']
    gcongr ?_ - _
    apply (meanLog_between (a := 0) hd ?_).2
    intro i hi
    have hi' : (1 : ℝ) ≤ d i := by exact_mod_cast hi
    exact ⟨log_nonneg hi', log_le_log (by linarith)
      (by exact_mod_cast (hdc i).trans (hj i (mem_univ i)))⟩
  · let d : ι → ℕ := fun i => if i = j then c j else 0
    have hd : 0 < mass d := mass_pos (i := j) (by simpa [d] using hc j)
    refine ⟨d, hd, ?_, ?_⟩
    · intro i
      by_cases he : i = j <;> simp [d, he]
    · rw [scoreInfinity_eq, log_div hpos.ne' hm.ne']
      suffices hv : meanLog d = log (c j) by rw [hv]
      have hbound : ∀ i, 0 < d i → log (c j) ≤ log (d i) ∧ log (d i) ≤ log (c j) := by
        intro i hi
        by_cases he : i = j
        · simp [d, he]
        · simp [d, he] at hi
      exact le_antisymm (meanLog_between hd hbound).2 (meanLog_between hd hbound).1

end CoordinateLaws
