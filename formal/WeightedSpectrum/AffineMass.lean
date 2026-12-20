import WeightedSpectrum.AffineCost

/-! The full dyadic mass sum. Overlapping classes are added in the
same cells before the fractional power is taken. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset MeasureTheory

def bins (t : ℕ) : Finset ℕ := range (2 * 2^t + 1)

def dyadic (μ : Measure ℝ) (t j : ℕ) : ℝ := μ.real (System.cell (2^t) j)

def powerSum (μ : Measure ℝ) (t : ℕ) : ℝ := ∑ j ∈ bins t, root (dyadic μ t j)

variable {μ : Measure ℝ}

theorem powerSum_nonneg (μ : Measure ℝ) (t : ℕ) : 0 ≤ powerSum μ t :=
  sum_nonneg fun _ _ => root_nonneg measureReal_nonneg

theorem in_bins {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) (t : ℕ) : ⌊2^t*x⌋₊ ∈ bins t := by
  obtain ⟨hx0, hx2⟩ := hx
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  have he : (⌊(2:ℝ)^t*x⌋₊ : ℝ) ≤ 2 * (2:ℝ)^t := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hx2 (by positivity)
  exact_mod_cast he

namespace System
variable {S : System} {α : ℝ} [IsProbabilityMeasure μ]

theorem Stationary.cell_sum (h : S.Stationary α μ) (t : ℕ) :
    ∑ j ∈ bins t, dyadic μ t j = 1 := by
  apply le_antisymm
  · exact S.cell_sum_le μ (2^t) [] (bins t)
  let A := ⋃ j ∈ bins t, cell (2^t) j
  have hfull : Set.univ ⊆ A ∪ (Set.Icc (0 : ℝ) 2)ᶜ := by
    intro x _
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 2
    · exact Or.inl (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨in_bins hx t, rfl⟩⟩)
    · exact Or.inr hx
  have hm := measureReal_mono (μ := μ) hfull
  rw [probReal_univ] at hm
  refine hm.trans ((measureReal_union_le _ _).trans ?_)
  rw [h.supported, add_zero]
  exact measureReal_biUnion_finset_le (bins t) (cell (2^t))

theorem Stationary.powerSum_pos (h : S.Stationary α μ) (t : ℕ) :
    0 < powerSum μ t := by
  have hu := root_sum_le (A := bins t) (P := dyadic μ t) (fun _ _ => measureReal_nonneg)
  rw [h.cell_sum, root, Real.one_rpow] at hu
  exact zero_lt_one.trans_le hu

/-- The power 17 clears the exponent 1/17. The remaining polynomial
is independent of any separation between distinct words. -/
theorem Stationary.powerSum_bound (h : S.Stationary α μ) (hα : 0 ≤ α) (hβ : α ≤ 1)
    (test : S.UpperTest α) (t : ℕ) :
    (powerSum μ t)^17 ≤ countBound t ^ 17 * (4 * countBound t)^16 *
      (S.b * (2 : ℝ)^t)^11 := by
  let g := fun i => ∑ j ∈ bins t, root (S.cellMass μ α t i j)
  let K := (4 * countBound t)^16 * (S.b * (2 : ℝ)^t)^11
  have hk : 0 ≤ K := by unfold K; positivity
  have hg : ∀ i ∈ S.groups t, 0 ≤ g i :=
    fun i _ => sum_nonneg fun j _ => root_nonneg (S.cellMass_nonneg hα hβ μ t i j)
  have hm : powerSum μ t ≤ ∑ i ∈ S.groups t, g i := by
    unfold powerSum g dyadic
    rw [sum_comm (s := S.groups t)]
    refine sum_le_sum fun j _ => ?_
    rw [h.group_sum t j]
    exact root_sum_le fun i _ => S.cellMass_nonneg hα hβ μ t i j
  have hc : ((S.groups t).card : ℝ) ≤ countBound t := by
    unfold countBound
    exact_mod_cast S.groups_card t
  have hu : ∑ i ∈ S.groups t, (g i)^17 ≤ (S.groups t).card * K := by
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul (S.groups t) (fun i => (g i)^17) K
        (fun _ hi => h.class_moment hα hβ test hi (bins t))
  refine (pow_le_pow_left₀ (powerSum_nonneg μ t) hm 17).trans ((pow_sum_le hg).trans ?_)
  calc
    _ ≤ ((S.groups t).card : ℝ)^16 * ((S.groups t).card * K) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = ((S.groups t).card : ℝ)^17 * K := by ring
    _ ≤ countBound t ^ 17 * K :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 17) hk
    _ = _ := (mul_assoc _ _ _).symm

end System
end WeightedSpectrum.Affine
