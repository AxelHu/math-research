import CriticalTubes.Winner
import CriticalTubes.Decay

noncomputable section

open MeasureTheory Real Filter Topology

namespace CriticalTubes

variable {ι Ω : Type*}

variable {s : Finset ℕ} {r D c : ℝ} {γ : ℕ → ℝ} {u v : ℝ}

/-- Both triangular halves of a symmetric array are controlled from
a one-sided hypothesis. Include the diagonal exactly once. -/
theorem overlap_bound {O : ℕ → ℕ → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ γ i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v = 1)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1)
    (hs : ∀ i j, O i j = O j i) (hd : ∀ i ∈ s, O i i ≤ γ i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i < j →
      O i j ≤ D * r ^ (j - i) * (γ i ^ u * γ j ^ v)) :
    (∑ i ∈ s, ∑ j ∈ s, O i j) ≤ (1 + 2 * D * (r / (1 - r))) * ∑ i ∈ s, γ i := by
  let A (i j : ℕ) := if i < j then O i j else 0
  have he (i j : ℕ) : O i j = (if i = j then O i i else 0) + A i j + A j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [A, h, h.ne, not_lt_of_ge h.le]
    · simp [A, h]
    · simp [A, h, h.ne', not_lt_of_ge h.le, hs i j]
  have hb : (∑ i ∈ s, ∑ j ∈ s, A i j) ≤ D * (r / (1 - r)) * ∑ i ∈ s, γ i :=
    forward_bound hg hu hv h hD hr hr' ho
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((if i = j then O i i else 0) + A i j + A j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
    _ = (∑ i ∈ s, O i i) + (∑ i ∈ s, ∑ j ∈ s, A i j) +
        ∑ i ∈ s, ∑ j ∈ s, A i j := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => A j i)]
      congr 2
      exact Finset.sum_congr rfl (fun i hi => by simp [hi])
    _ ≤ _ := by linarith only [Finset.sum_le_sum hd, hb]

variable [MeasurableSpace Ω] {μ : Measure Ω} {Y : ℕ → Ω → ℝ}

/-- Use every scale. The least maximizing index gives disjoint measurable
pieces and captures a fixed fraction of the original total mass. -/
theorem geometric_selection (h : s.Nonempty)
    (hY : ∀ i ∈ s, Measurable (Y i)) (hy : ∀ i ∈ s, Integrable (Y i) μ)
    (hy₀ : ∀ i ∈ s, ∀ x, 0 ≤ Y i x) (hg : ∀ i ∈ s, 0 ≤ γ i)
    (hc : 0 ≤ c) (hl : ∀ i ∈ s, c * γ i ≤ ∫ x, Y i x ∂μ)
    (hd : ∀ i ∈ s, (∫ x, Y i x ∂μ) ≤ γ i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v = 1)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i < j →
      (∫ x, min (Y i x) (Y j x) ∂μ) ≤ D * r ^ (j - i) * (γ i ^ u * γ j ^ v)) :
    ∃ E : ℕ → Set Ω, (∀ i ∈ s, MeasurableSet (E i)) ∧
      Set.PairwiseDisjoint (↑s) E ∧ (∀ x, ∃ i ∈ s, x ∈ E i) ∧
      c ^ 2 / (1 + 2 * D * (r / (1 - r))) * (∑ i ∈ s, γ i) ≤
        ∑ i ∈ s, ∫ x in E i, Y i x ∂μ := by
  have hp : 0 < 1 - r := sub_pos.mpr hr'
  refine ⟨wins s Y, fun _ hi => wins.measurable hY hi, wins.disjoint s Y,
    wins.exists h Y, winner_integral h hY hy hy₀ hc (by positivity) hl ?_⟩
  apply overlap_bound (O := fun i j => ∫ x, min (Y i x) (Y j x) ∂μ)
    hg hu hv hw hD hr hr' _ _ ho
  · exact fun i j => by simp only [min_comm (Y i _) (Y j _)]
  · exact fun i hi => by simpa using hd i hi

end CriticalTubes
