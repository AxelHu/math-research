import AnalyticSpectrum.Cells

/-! Actual incidences of two labels on the same finite set. A comparison
measure on the second label is formed by dividing the mass of each first
label equally among M slots, leaving unused slots empty. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I J K : Type*} [Fintype I] [DecidableEq J] [DecidableEq K]

def neighbors (h : I → K) (g : I → J) (k : K) : Finset J :=
  (univ.filter (fun i => h i = k)).image g

theorem mem_neighbors (h : I → K) (g : I → J) (i : I) :
    g i ∈ neighbors h g (h i) :=
  mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩, rfl⟩

variable {h : I → K} {g : I → J} {a : I → ℝ} {M : ℕ}

theorem overlap_pos (ha : IsLaw a) (hm : ∀ k, (neighbors h g k).card ≤ M) :
    0 < (M : ℝ) := by
  obtain ⟨i, _⟩ := ha.exists_pos
  have hcard : 0 < (neighbors h g (h i)).card :=
    card_pos.mpr ⟨_, mem_neighbors h g i⟩
  exact Nat.cast_pos.mpr (hcard.trans_le (hm _))

variable [Fintype K]

def coverMass (h : I → K) (g : I → J) (a : I → ℝ) (M : ℕ) (j : J) : ℝ :=
  ∑ k, if j ∈ neighbors h g k then cell h a k / M else 0

omit [Fintype K] in
theorem cover_term_nonneg (ha : IsLaw a) (h : I → K) (g : I → J) (M : ℕ) (j : J) (k : K) :
    0 ≤ if j ∈ neighbors h g k then cell h a k / M else 0 :=
  ite_nonneg (div_nonneg (cell_nonneg h ha.nonneg k) (Nat.cast_nonneg M)) le_rfl

theorem cover_nonneg (ha : IsLaw a) (h : I → K) (g : I → J) (M : ℕ) (j : J) :
    0 ≤ coverMass h g a M j :=
  sum_nonneg fun k _ => cover_term_nonneg ha h g M j k

theorem cover_ge (ha : IsLaw a) (h : I → K) (g : I → J) (M : ℕ) (i : I) :
    cell h a (h i) / (M : ℝ) ≤ coverMass h g a M (g i) := by
  have hsum := single_le_sum (s := univ)
    (fun k _ => cover_term_nonneg ha h g M (g i) k) (mem_univ (h i))
  rw [if_pos (mem_neighbors h g i)] at hsum
  exact hsum

variable [Fintype J]

theorem cover_total_le (ha : IsLaw a) (hm : ∀ k, (neighbors h g k).card ≤ M) :
    ∑ j, coverMass h g a M j ≤ 1 := by
  have hM := overlap_pos ha hm
  unfold coverMass
  rw [sum_comm, ← (ha.cells h).total]
  apply sum_le_sum
  intro k _
  have hcard : ((neighbors h g k).card : ℝ) ≤ M := Nat.cast_le.mpr (hm k)
  calc
    _ = ((neighbors h g k).card : ℝ) * (cell h a k / M) := by
      rw [← sum_filter]
      simp
    _ ≤ (M : ℝ) * (cell h a k / M) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg (cell_nonneg h ha.nonneg k) hM.le)
    _ = cell h a k := mul_div_cancel₀ _ hM.ne'

omit [Fintype J] in
theorem cover_support (ha : IsLaw a) (hm : ∀ k, (neighbors h g k).card ≤ M)
    (j : J) (hj : 0 < cell g a j) : 0 < coverMass h g a M j := by
  have hex : ∃ i, g i = j ∧ 0 < a i := by
    by_contra! hn
    exact hj.not_ge (sum_nonpos (fun i hi => hn i (mem_filter.mp hi).2))
  obtain ⟨i, rfl, hi⟩ := hex
  exact (div_pos (hi.trans_le (le_own_cell h ha.nonneg i)) (overlap_pos ha hm)).trans_le
    (cover_ge ha h g M i)

theorem cover_KL_nonneg (ha : IsLaw a) (hm : ∀ k, (neighbors h g k).card ≤ M) :
    0 ≤ KL (cell g a) (coverMass h g a M) := by
  have hkl := KL_mass_bound (ha.cells g).nonneg (cover_nonneg ha h g M) (cover_support ha hm)
  rw [(ha.cells g).total] at hkl
  exact (sub_nonneg.mpr (cover_total_le ha hm)).trans hkl

end AnalyticSpectrum
