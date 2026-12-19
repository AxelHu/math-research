import Mathlib.MeasureTheory.Integral.Bochner.Set
import CriticalTubes.Integrated

noncomputable section

open MeasureTheory Real Filter Topology

namespace CriticalTubes

variable {ι Ω : Type*}

open scoped Classical
variable [LinearOrder ι] {Y : ι → Ω → ℝ} {s : Finset ι}

def wins (s : Finset ι) (Y : ι → Ω → ℝ) (i : ι) : Set Ω :=
  {x | ∀ j ∈ s, if j < i then Y j x < Y i x else Y j x ≤ Y i x}

theorem wins.dominates {i j : ι} {x : Ω} (hi : x ∈ wins s Y i) (hj : j ∈ s) :
    Y j x ≤ Y i x := by
  have h := hi j hj
  split_ifs at h with he
  · exact h.le
  · exact h

theorem wins.disjoint (s : Finset ι) (Y : ι → Ω → ℝ) :
    Set.PairwiseDisjoint (↑s) (wins s Y) := by
  intro i hi j hj hne
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt.mpr (wins.dominates hxi hj)) (by simpa [h] using hxj i hi)
  · exact (not_lt.mpr (wins.dominates hxj hi)) (by simpa [h] using hxi j hj)

theorem wins.exists (h : s.Nonempty) (Y : ι → Ω → ℝ) (x : Ω) :
    ∃ i ∈ s, x ∈ wins s Y i := by
  obtain ⟨k, hk, hm⟩ := s.exists_max_image (fun i => Y i x) h
  let Z := s.filter fun j => Y j x = Y k x
  have hz : Z.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  let i := Z.min' hz
  have hi : i ∈ s ∧ Y i x = Y k x := Finset.mem_filter.mp (Z.min'_mem hz)
  refine ⟨i, hi.1, ?_⟩
  intro j hj
  rw [hi.2]
  split_ifs with he
  · apply lt_of_le_of_ne (hm j hj)
    intro hh
    exact he.not_ge (Z.min'_le j (Finset.mem_filter.mpr ⟨hj, hh⟩))
  · exact hm j hj

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem wins.measurable (hY : ∀ i ∈ s, Measurable (Y i)) {i : ι} (hi : i ∈ s) :
    MeasurableSet (wins s Y i) := by
  rw [show wins s Y i = ⋂ j : s, {x | if j.val < i then Y j.val x < Y i x
      else Y j.val x ≤ Y i x} by ext x; simp [wins]]
  apply MeasurableSet.iInter
  intro j
  by_cases h : j.val < i
  · simpa [h] using measurableSet_lt (hY j j.property) (hY i hi)
  · simpa [h] using measurableSet_le (hY j j.property) (hY i hi)

def winnerValue (s : Finset ι) (Y : ι → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i ∈ s, (wins s Y i).indicator (Y i) x

omit [MeasurableSpace Ω] in
theorem winnerValue_eq {i : ι} {x : Ω} (hi : i ∈ s) (hx : x ∈ wins s Y i) :
    winnerValue s Y x = Y i x := by
  unfold winnerValue
  rw [Finset.sum_eq_single_of_mem i hi, Set.indicator_of_mem hx]
  intro j hj hne
  exact Set.indicator_of_notMem (fun hj' => Set.disjoint_left.mp
    (wins.disjoint s Y hj hi hne) hj' hx) _

theorem winner_integral (h : s.Nonempty)
    (hY : ∀ i ∈ s, Measurable (Y i)) (hy : ∀ i ∈ s, Integrable (Y i) μ)
    (hy₀ : ∀ i ∈ s, ∀ x, 0 ≤ Y i x) {γ : ι → ℝ} {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 < C) (hl : ∀ i ∈ s, c * γ i ≤ ∫ x, Y i x ∂μ)
    (hb : (∑ i ∈ s, ∑ j ∈ s, ∫ x, min (Y i x) (Y j x) ∂μ) ≤ C * ∑ i ∈ s, γ i) :
    c ^ 2 / C * (∑ i ∈ s, γ i) ≤ ∑ i ∈ s, ∫ x in wins s Y i, Y i x ∂μ := by
  have hw (i : ι) (hi : i ∈ s) := (hy i hi).indicator (wins.measurable hY hi)
  have hm : Integrable (winnerValue s Y) μ :=
    integrable_finset_sum s (f := fun i => (wins s Y i).indicator (Y i)) hw
  have hd (i : ι) (hi : i ∈ s) (x : Ω) : Y i x ≤ winnerValue s Y x := by
    obtain ⟨j, hj, hx⟩ := wins.exists h Y x
    rw [winnerValue_eq hj hx]
    exact wins.dominates hx hi
  obtain ⟨k, hk⟩ := h
  refine le_trans (integrated_energy hy hy₀ hm
    (fun x => (hy₀ k hk x).trans (hd k hk x)) hd hc hC hl hb) (le_of_eq ?_)
  unfold winnerValue
  rw [integral_finset_sum s (f := fun i => (wins s Y i).indicator (Y i)) hw]
  exact Finset.sum_congr rfl (fun _ hi => integral_indicator (wins.measurable hY hi))

end CriticalTubes
