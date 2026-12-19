import CoordinateLaws.ClipScore
import CoordinateLaws.PrefixScore
import CoordinateLaws.Rigidity

/-! Exact shape of every maximizer, and a finite algorithm attaining it.
The threshold set is independent of any ordering of the alphabet. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real
variable {ι : Type*} [Fintype ι]

def candidate (q : ℝ) (c : ι → ℕ) (k : ℕ) : ι → ℕ :=
  if q ≤ 1 then cap c k else fullPrefix c k

def levels (c : ι → ℕ) := Icc 1 (largest c)

theorem prefix_level {c : ι → ℕ} {k : ℕ} (h : 0 < mass (fullPrefix c k)) :
    k ≤ largest c := by
  by_contra! hlt
  have hzero : ∀ i, fullPrefix c k i = 0 := fun i =>
    if_neg (not_le.mpr ((le_largest c i).trans_lt hlt))
  simp [mass, hzero] at h

theorem candidate_feasible [Nonempty ι] (q : ℝ) {c : ι → ℕ} {k : ℕ}
    (hk : k ∈ levels c) : Feasible c (candidate q c k) := by
  obtain ⟨i, _, htop⟩ := univ.exists_mem_eq_sup univ_nonempty c
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
  have hi : k ≤ c i := hhi.trans_eq htop
  rw [candidate]
  split
  · refine ⟨cap_le c k, mass_pos (i := i) ?_⟩
    rw [cap, min_eq_right hi]
    exact hlo
  · refine ⟨prefix_le c k, mass_pos (i := i) ?_⟩
    rw [fullPrefix, if_pos hi]
    exact hlo.trans hi

theorem dominates {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ}
    (hd : Feasible c d) :
    ∃ k ∈ levels c, score q c d ≤ score q c (candidate q c k) := by
  rcases le_or_gt q 1 with hl | hh
  · obtain ⟨k, hpos, htop, _, hs⟩ := cap_improves hq hl hd.1 hd.2
    exact ⟨k, mem_Icc.mpr ⟨hpos, htop⟩, by rwa [candidate, if_pos hl]⟩
  · obtain ⟨hpos, he, hs⟩ := prefix_improves hh hd.1 hd.2
    exact ⟨cutoff q (meanLog d), mem_Icc.mpr ⟨hpos, prefix_level he⟩,
      by rwa [candidate, if_neg (not_le.mpr hh)]⟩

theorem optimal_cap {q : ℝ} (hq : 0 ≤ q) (hl : q ≤ 1) {c d : ι → ℕ}
    (hd : Maximizes q c d) : ∃ k ∈ levels c, d = cap c k := by
  obtain ⟨k, hk, hmax⟩ := (range (largest c + 1)).exists_max_image
    (gain q (meanLog d)) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have he : d = cap c k := unique_step hq hd (cap_le c k) fun i =>
    gain_cap hl (hd.1.1 i) (hmax (d i) (mem_range.mpr
      (Nat.lt_succ_of_le ((hd.1.1 i).trans (le_largest c i)))))
  refine ⟨k, mem_Icc.mpr ⟨Nat.pos_of_ne_zero ?_, Nat.le_of_lt_succ (mem_range.mp hk)⟩, he⟩
  intro hzero
  have hpos := hd.1.2
  simp [he, hzero, mass, cap] at hpos

theorem optimal_prefix {q : ℝ} (hq : 1 < q) {c d : ι → ℕ}
    (hd : Maximizes q c d) : d = fullPrefix c (cutoff q (meanLog d)) :=
  unique_step (zero_le_one.trans hq.le) hd (prefix_le c _)
    (fun i => gain_prefix hq (meanLog d) (hd.1.1 i))

theorem optimal_shape {q : ℝ} (hq : 0 ≤ q) {c d : ι → ℕ}
    (hd : Maximizes q c d) : ∃ k ∈ levels c, d = candidate q c k := by
  rcases le_or_gt q 1 with hl | hh
  · simpa only [candidate, if_pos hl] using optimal_cap hq hl hd
  · have he := optimal_prefix hh hd
    have hepos := hd.1.2
    rw [he] at hepos
    exact ⟨_, mem_Icc.mpr ⟨cutoff_pos _ _, prefix_level hepos⟩,
      by rw [candidate, if_neg (not_le.mpr hh)]; exact he⟩

theorem finite_maximum [Nonempty ι] {q : ℝ} (hq : 0 ≤ q) {c : ι → ℕ}
    (hc : ∀ i, 0 < c i) :
    ∃ k ∈ levels c, Maximizes q c (candidate q c k) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hnon : (levels c).Nonempty :=
    nonempty_Icc.mpr ((hc i).trans_le (le_largest c i))
  obtain ⟨k, hk, hmax⟩ := (levels c).exists_max_image
    (fun j => score q c (candidate q c j)) hnon
  refine ⟨k, hk, candidate_feasible q hk, ?_⟩
  intro d hd
  obtain ⟨j, hj, hs⟩ := dominates hq hd
  exact hs.trans (hmax j hj)

end CoordinateLaws.Optimal
