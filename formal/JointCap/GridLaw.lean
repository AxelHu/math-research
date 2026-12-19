import JointCap.GridTransfer
import JointCap.GridInfinity

/-! Entropy on an ambient alphabet, computed on the positive support of a law.
All applications below prove that the supports in question are finite. -/

noncomputable section

open Real Filter Topology
open scoped Classical

namespace JointCap

variable {B V ι : Type*}

def occupiedLabels (m : B → ℝ) : Finset B :=
  if h : {z | 0 < m z}.Finite then h.toFinset else ∅

def lawRenyi (m : B → ℝ) (q : ℝ) : ℝ :=
  if q = 1 then -∑ z ∈ occupiedLabels m, m z * log (m z)
  else log (∑ z ∈ occupiedLabels m, m z ^ q) / (1 - q)

def lawMinEntropy (m : B → ℝ) : ℝ := -log (sSup (Set.range m))

structure EntropyGap (m t : B → ℝ) (C : ℝ) : Prop where
  left : {z | 0 < m z}.Finite
  right : {z | 0 < t z}.Finite
  finite : ∀ q : ℝ, 0 ≤ q → |lawRenyi m q - lawRenyi t q| ≤ C
  peak : |lawMinEntropy m - lawMinEntropy t| ≤ C

theorem lawRenyi_zero (m : B → ℝ) :
    lawRenyi m 0 = log (occupiedLabels m).card := by
  simp [lawRenyi]

theorem EntropyGap.symm {m t : B → ℝ} {C : ℝ} (h : EntropyGap m t C) :
    EntropyGap t m C :=
  ⟨h.right, h.left, fun q hq => by rw [abs_sub_comm]; exact h.finite q hq,
    by rw [abs_sub_comm]; exact h.peak⟩

theorem EntropyGap.normalized {m t : B → ℝ} {C n : ℝ} (h : EntropyGap m t C)
    (hn : 0 < n) :
    (∀ q : ℝ, 0 ≤ q → |lawRenyi m q / n - lawRenyi t q / n| ≤ C / n) ∧
    |lawMinEntropy m / n - lawMinEntropy t / n| ≤ C / n := by
  constructor
  · intro q hq
    rw [← sub_div, abs_div, abs_of_pos hn]
    exact (div_le_div_iff_of_pos_right hn).mpr (h.finite q hq)
  · rw [← sub_div, abs_div, abs_of_pos hn]
    exact (div_le_div_iff_of_pos_right hn).mpr h.peak

theorem entropyGap_rate (C : ℝ) : Tendsto (fun n : ℝ => C / n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {a : Family V}

theorem grid_positive_support (hp : ∀ i, 0 < a.p i) (k : a.I → B) :
    {z | 0 < gridMass a k z} = (gridCells a k Finset.univ : Set B) := by
  ext z
  constructor
  · intro hz
    have h : 0 < ∑ i with k i = z, a.p i := hz
    obtain ⟨i, hi⟩ := Finset.nonempty_of_sum_ne_zero h.ne'
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  · exact fun hz => gridMass_pos_of_mem hp hz

theorem grid_occupied (hp : ∀ i, 0 < a.p i) (k : a.I → B) :
    occupiedLabels (gridMass a k) = gridCells a k Finset.univ := by
  have hf : {z | 0 < gridMass a k z}.Finite := by
    rw [grid_positive_support hp k]
    exact Finset.finite_toSet _
  rw [occupiedLabels, dif_pos hf]
  ext z
  rw [Set.Finite.mem_toFinset, grid_positive_support hp k]
  rfl

theorem grid_lawRenyi (hp : ∀ i, 0 < a.p i) (k : a.I → B) (q : ℝ) :
    lawRenyi (gridMass a k) q = gridRenyi a k q := by
  rw [lawRenyi, grid_occupied hp k, gridRenyi, gridEntropy_eq, gridPower]

theorem grid_lawMinEntropy (hp : ∀ i, 0 < a.p i) {k : a.I → B}
    {j : a.I} (hj : ∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) :
    lawMinEntropy (gridMass a k) = -log (gridMass a k (k j)) := by
  have hm : IsGreatest (Set.range (gridMass a k)) (gridMass a k (k j)) := by
    refine ⟨⟨k j, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : 0 < gridMass a k z
    · have hm : z ∈ (gridCells a k Finset.univ : Set B) := by
        rw [← grid_positive_support hp k]
        exact hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      exact hj i
    · exact (not_lt.mp hz).trans (gridMass_pos k hp j).le
  rw [lawMinEntropy, hm.csSup_eq]

theorem cubeCoupling_gap [Fintype ι] {c D : ℝ} {u w : a.I → ι → ℤ}
    (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (h : ∀ i, u i ∈ cubeNeighbors c D (w i)) :
    EntropyGap (gridMass a u) (gridMass a w)
      (log (cubeNeighborCount (Fintype.card ι) c D)) := by
  obtain ⟨hf, hi⟩ := cubeCoupling_entropy hp htotal h
  constructor
  · rw [grid_positive_support hp u]
    exact Finset.finite_toSet _
  · rw [grid_positive_support hp w]
    exact Finset.finite_toSet _
  · intro q hq
    rw [grid_lawRenyi hp u, grid_lawRenyi hp w]
    exact hf q hq
  · obtain ⟨j, hj⟩ := grid_peak_exists u htotal
    obtain ⟨t, ht⟩ := grid_peak_exists w htotal
    rw [grid_lawMinEntropy hp hj, grid_lawMinEntropy hp ht, neg_sub_neg, abs_sub_comm]
    exact hi j t hj ht

end JointCap
