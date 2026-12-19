import AnalyticSpectrum.Neighbors
import AnalyticSpectrum.Renyi

/-! Bounded multiplicity for two observations of the same rows.
No independence is assumed. The error is uniform up to both endpoints. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq J] [DecidableEq K]
  {h : I → K} {g : I → J} {a p : I → ℝ} {M : ℕ} {q : ℝ}

omit [Fintype J] in
theorem cover_log_le (ha : IsLaw a) (hm : ∀ k, (neighbors h g k).card ≤ M) (i : I) :
    a i * log (cell g a (g i) / coverMass h g a M (g i)) ≤
      a i * log (cell g a (g i)) - a i * log (cell h a (h i)) + a i * log M := by
  rcases (ha.nonneg i).eq_or_lt with hi|hi
  · simp [← hi]
  have hg := hi.trans_le (le_own_cell g ha.nonneg i)
  have hh := hi.trans_le (le_own_cell h ha.nonneg i)
  have hM := overlap_pos ha hm
  have hc := cover_ge ha h g M i
  have hs := div_pos hh hM
  have hlog := log_le_log hs hc
  rw [log_div hh.ne' hM.ne'] at hlog
  rw [log_div hg.ne' (hs.trans_le hc).ne']
  linarith [mul_le_mul_of_nonneg_left hlog hi.le]

theorem shannon_overlap (ha : IsLaw a) (hm : ∀ k, (neighbors h g k).card ≤ M) :
    Shannon (cell g a) ≤ Shannon (cell h a) + log M := by
  have hkl := cover_KL_nonneg ha hm
  unfold KL at hkl
  rw [sum_cells_mul g a (fun j => log (cell g a j / coverMass h g a M j))] at hkl
  have hsum := hkl.trans (sum_le_sum (fun i _ => cover_log_le ha hm i))
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ha.total, one_mul,
    ← sum_cells_mul g a (fun j => log (cell g a j)),
    ← sum_cells_mul h a (fun k => log (cell h a k))] at hsum
  unfold Shannon
  linarith

theorem shannon_overlap_abs (ha : IsLaw a)
    (hm : ∀ k, (neighbors h g k).card ≤ M) (hm' : ∀ j, (neighbors g h j).card ≤ M) :
    |Shannon (cell g a) - Shannon (cell h a)| ≤ log M := by
  rw [abs_le]
  constructor <;> linarith [shannon_overlap ha hm, shannon_overlap ha hm']

def gridEntropy {L : Type*} [Fintype L] (H : L → ℝ) (q : ℝ) : ℝ :=
  if q = 1 then Shannon H else renyi H q

variable [Nonempty J] [Nonempty K]

theorem renyi_overlap (hp : ∀ i, 0 < p i) (hg : ∀ j, 0 < cell g p j)
    (hh : ∀ k, 0 < cell h p k) (hm : ∀ k, (neighbors h g k).card ≤ M)
    (hq : 0 ≤ q) (hq' : q < 1) :
    renyi (cell g p) q ≤ renyi (cell h p) q + log M := by
  obtain ⟨a, ha, he⟩ := (renyi_max hp hg hq hq').1
  have hlu : Shannon (cell h a) - q / (1 - q) * KL a p ≤ renyi (cell h p) q :=
    (renyi_max hp hh hq hq').2 ⟨a, ha, rfl⟩
  rw [he]
  linarith [shannon_overlap ha hm]

/-- A common incidence bound controls the discrepancy with no blowup at one.
Here the label types consist of the occupied cells. -/
theorem grid_overlap (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1)
    (hg : ∀ j, 0 < cell g p j) (hh : ∀ k, 0 < cell h p k)
    (hm : ∀ k, (neighbors h g k).card ≤ M) (hm' : ∀ j, (neighbors g h j).card ≤ M)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |gridEntropy (cell g p) q - gridEntropy (cell h p) q| ≤ log M := by
  rcases hq'.eq_or_lt with he|hlt
  · simp only [gridEntropy, if_pos he]
    exact shannon_overlap_abs ⟨fun i => (hp i).le, ht⟩ hm hm'
  · simp only [gridEntropy, if_neg hlt.ne, abs_le]
    constructor <;> linarith [renyi_overlap hp hg hh hm hq hlt, renyi_overlap hp hh hg hm' hq hlt]

end AnalyticSpectrum
