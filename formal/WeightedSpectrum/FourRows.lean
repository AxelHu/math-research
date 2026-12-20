import WeightedSpectrum.FourMesh

/-! The rows collect cylinders according to their left endpoint at the
coarse scale. The same rows can be read at any subsequent resolution. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Finset MeasureTheory
open Affine (root root_nonneg powerSum dyadic bins in_bins)
open Affine.System (cell measurable_cell)

variable (S : System)

def row (n i : ℕ) : Finset Word := (S.crossing n).filter (fun w => S.leftCell n w = i)

def rowMass (p : Law) (n i : ℕ) : ℝ :=
  ∑ w ∈ S.row n i, weight p.prob w

def piece (μ : Measure ℝ) (w : Word) (l j : ℕ) : ℝ :=
  μ.real (S.act w ⁻¹' cell (2^l) j)

def entry (p : Law) (μ : Measure ℝ) (n i l j : ℕ) : ℝ :=
  ∑ w ∈ S.row n i, weight p.prob w * S.piece μ w l j

theorem rowMass_nonneg (p : Law) (n i : ℕ) : 0 ≤ S.rowMass p n i :=
  sum_nonneg (fun _ _ => (weight_pos p.pos _).le)

theorem entry_nonneg (p : Law) (μ : Measure ℝ) (n i l j : ℕ) :
    0 ≤ S.entry p μ n i l j :=
  sum_nonneg (fun _ _ => mul_nonneg (weight_pos p.pos _).le measureReal_nonneg)

variable {S} {p : Law} {μ : Measure ℝ}

theorem Stationary.row_sum (h : S.Stationary p μ) (n l j : ℕ) :
    ∑ i ∈ bins n, S.entry p μ n i l j = dyadic μ l j := by
  rw [dyadic, h.expand (S.depth*n) (2^n) (measurable_cell _ _)]
  exact sum_fiberwise_of_maps_to
    (show ∀ w ∈ S.crossing n, S.leftCell n w ∈ bins n from fun w _ => S.leftCell_mem n w)
    (fun w => weight p.prob w * S.piece μ w l j)

theorem Stationary.entry_le (h : S.Stationary p μ) (n i l j : ℕ)
    (hi : i ∈ bins n) : S.entry p μ n i l j ≤ dyadic μ l j := by
  rw [← h.row_sum n]
  exact single_le_sum (f:=fun i => S.entry p μ n i l j)
    (fun _ _ => S.entry_nonneg _ _ _ _ _ _) hi

variable [IsProbabilityMeasure μ]

theorem Stationary.entry_zero (h : S.Stationary p μ) {n i l j : ℕ}
    (hr : ∀ w ∈ S.crossing n, S.leftCell n w = i →
      ∀ x ∈ Set.Icc (0:ℝ) 1, ⌊2^l*S.act w x⌋₊ ≠ j) :
    S.entry p μ n i l j = 0 := by
  apply sum_eq_zero
  intro w hw
  obtain ⟨hf,he⟩ := mem_filter.mp hw
  refine mul_eq_zero_of_right _ (measureReal_mono_null ?_ h.supported)
  intro x hx hin
  exact hr w hf he x hin hx

theorem Stationary.coarse_bound (h : S.Stationary p μ) (n : ℕ) :
    powerSum μ n ≤ (2:ℝ) * ∑ i ∈ bins n, root (S.rowMass p n i) := by
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num]
  refine limited_root neighbors (fun i _ => neighbors_card i)
    (fun _ _ => measureReal_nonneg) (fun _ _ => S.rowMass_nonneg _ _ _) ?_
  intro j _
  rw [← h.row_sum n, sum_filter]
  refine sum_le_sum (fun i _ => ?_)
  split_ifs with hmem
  · exact sum_le_sum fun w _ => mul_le_of_le_one_right (weight_pos p.pos w).le measureReal_le_one
  · apply le_of_eq
    apply h.entry_zero
    intro w hw hw' x hx hxy
    exact hmem (hw' ▸ hxy ▸ neighbor_of hw hx)

theorem Stationary.piece_bound (h : S.Stationary p μ) {w : Word} {n : ℕ}
    (hw : w ∈ S.crossing n) (m : ℕ) :
    powerSum μ m ≤ (↑(S.b+1:ℕ):ℝ) * ∑ j ∈ bins (n+m), root (S.piece μ w (n+m) j) := by
  refine limited_root (S.preCells w n m) (fun _ _ => S.preCells_card _ _ _ _)
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg) ?_
  intro i _
  let A := (bins (n+m)).filter (fun j => i ∈ S.preCells w n m j)
  let V := fun j => S.act w ⁻¹' cell (2^(n+m)) j
  have hcover : cell (2^m) i ⊆ (⋃ j ∈ A, V j) ∪ (Set.Icc (0:ℝ) 1)ᶜ := by
    intro x hx
    by_cases hr : x ∈ Set.Icc (0:ℝ) 1
    · have hy := S.act_range w hr
      have hm := in_bins ⟨hy.1,hy.2.trans (by norm_num)⟩ (n+m)
      have hi : ⌊2^m*x⌋₊ = i := hx
      exact Or.inl (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
        ⟨mem_filter.mpr ⟨hm,hi ▸ source_cell_of hw hr m⟩,rfl⟩⟩)
    · exact Or.inr hr
  refine (measureReal_mono (μ:=μ) hcover).trans ((measureReal_union_le _ _).trans ?_)
  rw [h.supported, add_zero]
  exact measureReal_biUnion_finset_le A V

theorem Stationary.fine_bound (h : S.Stationary p μ) (n m : ℕ) :
    (∑ i ∈ bins n, ∑ j ∈ bins (n+m), root (S.entry p μ n i (n+m) j))
      ≤ (2:ℝ) * powerSum μ (n+m) := by
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num]
  refine limited_sum (origins m) (fun j _ => origins_card m j)
    (fun _ _ => root_nonneg measureReal_nonneg) ?_
  intro i hi
  rw [sum_filter]
  refine sum_le_sum fun j _ => ?_
  split_ifs with hmem
  · exact root_mono (S.entry_nonneg _ _ _ _ _ _) (h.entry_le _ _ _ _ hi)
  · have hz : S.entry p μ n i (n+m) j = 0 := by
      apply h.entry_zero
      intro w hw hw' x hx hxy
      exact hmem (hw' ▸ hxy ▸ origin_of hw hx m)
    rw [hz, Affine.root_zero]

end WeightedSpectrum.Four.System
