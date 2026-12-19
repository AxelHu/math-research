import AnalyticSpectrum.Occupied

/-! A finite coupling table suffices to transfer all low orders between two
grids. Empty rows, empty columns and zero entries are allowed. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

omit [DecidableEq K] in
theorem first_marginal (W : J → K → ℝ) :
    cell Prod.fst (fun x : J × K => W x.1 x.2) = fun j => ∑ k, W j k := by
  funext j
  rw [cell, sum_filter, Fintype.sum_prod_type, sum_comm]
  simp

omit [DecidableEq J] in
theorem second_marginal (W : J → K → ℝ) :
    cell Prod.snd (fun x : J × K => W x.1 x.2) = fun k => ∑ j, W j k := by
  funext k
  rw [cell, sum_filter, Fintype.sum_prod_type]
  simp

/-- The two incidence hypotheses count positive entries in individual rows
and columns of W. Both marginals and the comparison are computed from W. -/
theorem coupling_overlap {W : J → K → ℝ} {M : ℕ} {q : ℝ}
    (hW : ∀ j k, 0 ≤ W j k) (ht : ∑ j, ∑ k, W j k = 1)
    (hcol : ∀ k, (univ.filter (fun j => 0 < W j k)).card ≤ M)
    (hrow : ∀ j, (univ.filter (fun k => 0 < W j k)).card ≤ M)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |occupiedEntropy (fun j => ∑ k, W j k) q -
      occupiedEntropy (fun k => ∑ j, W j k) q| ≤ log M := by
  let p (x : J × K) := W x.1 x.2
  have hp : IsLaw p := by
    refine ⟨fun x => hW x.1 x.2, ?_⟩
    rw [Fintype.sum_prod_type]
    exact ht
  rw [← first_marginal W, ← second_marginal W]
  refine occupied_overlap hp ?_ ?_ hq hq'
  · intro k
    refine (card_le_card ?_).trans (hcol k)
    intro j hj
    obtain ⟨⟨j', k'⟩, hmem, he⟩ := mem_image.mp hj
    obtain ⟨_, hpos, hk⟩ := mem_filter.mp hmem
    change j' = j at he
    change k' = k at hk
    subst j' k'
    exact mem_filter.mpr ⟨mem_univ j, hpos⟩
  · intro j
    refine (card_le_card ?_).trans (hrow j)
    intro k hk
    obtain ⟨⟨j', k'⟩, hmem, he⟩ := mem_image.mp hk
    obtain ⟨_, hpos, hj⟩ := mem_filter.mp hmem
    change k' = k at he
    change j' = j at hj
    subst j' k'
    exact mem_filter.mpr ⟨mem_univ k, hpos⟩

end AnalyticSpectrum
