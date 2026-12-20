import WeightedSpectrum.FourTilt

/-! Moment estimates for the actual projected law. The finite bins
coincide with the ones used for the full integer-grid formula. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Finset MeasureTheory
open Affine (bins dyadic powerSum powerSum_nonneg in_bins root root_zero root_nonneg
  root_moment root_sum_le pow_sum_le)
open Affine.System (cell)

def countBound (S : System) (t : ℕ) : ℝ :=
  ((S.extent : ℝ)+1)^2 * (2*(t:ℝ)+1)^2

theorem countBound_pos (S : System) (t : ℕ) : 0 < S.countBound t :=
  by unfold countBound; positivity

theorem countBound_ge (S : System) (t : ℕ) :
    ((S.groups t).card : ℝ) ≤ S.countBound t := by
  have hg : ((S.groups t).card : ℝ) ≤ ((S.extent : ℝ)*t+1)^2 :=
    by exact_mod_cast S.groups_card t
  rw [countBound, ← mul_pow]
  exact hg.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) _)

variable {S : System} {p : Law} {C : Costs S} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Stationary.class_moment (h : S.Stationary p μ) (test : C.Test p)
    {t : ℕ} {i : ℕ × ℕ} (D : Finset ℕ) :
    (∑ j ∈ D, root (S.cellMass μ p t i j))^17 ≤
      (4:ℝ)^16 * (S.b * (2 : ℝ)^t)^14 := by
  let U := C.cells (2^t) i
  let f := S.cellMass μ p t i
  have hpos : ∀ j, 0 ≤ f j := S.cellMass_nonneg p μ t i
  have he : ∑ j ∈ D, root (f j) = ∑ j ∈ D ∩ U, root (f j) := by
    refine (sum_subset inter_subset_left ?_).symm
    intro j hj hj'
    have hn : j ∉ U := fun hmem => hj' (mem_inter.mpr ⟨hj, hmem⟩)
    rw [show f j = 0 from h.cellMass_zero hn, root_zero]
  rw [show (∑ j ∈ D, root (S.cellMass μ p t i j)) = _ from he]
  refine (root_moment (A := D ∩ U) (P := f) (fun j _ => hpos j)).trans ?_
  refine le_trans ?_ (C.cells_cost p test t i)
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) _)
    (S.cellMass_sum_le p μ t i _) (sum_nonneg fun j _ => hpos j) (by positivity)

theorem Stationary.cell_sum (h : S.Stationary p μ) (t : ℕ) :
    ∑ j ∈ bins t, dyadic μ t j = 1 := by
  apply le_antisymm
  · exact S.cell_sum_le μ (2^t) [] (bins t)
  let A := ⋃ j ∈ bins t, cell (2^t) j
  have hfull : Set.univ ⊆ A ∪ (Set.Icc (0 : ℝ) 1)ᶜ := by
    intro x _
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact Or.inl (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨in_bins ⟨hx.1,hx.2.trans (by norm_num)⟩ t, rfl⟩⟩)
    · exact Or.inr hx
  have hm := measureReal_mono (μ := μ) hfull
  rw [probReal_univ] at hm
  refine hm.trans ((measureReal_union_le _ _).trans ?_)
  rw [h.supported, add_zero]
  exact measureReal_biUnion_finset_le (bins t) (cell (2^t))

theorem Stationary.powerSum_pos (h : S.Stationary p μ) (t : ℕ) :
    0 < powerSum μ t := by
  have hu := root_sum_le (A := bins t) (P := dyadic μ t) (fun _ _ => measureReal_nonneg)
  rw [h.cell_sum, root, Real.one_rpow] at hu
  exact zero_lt_one.trans_le hu

/-- The power 17 clears the exponent 1/17. The remaining polynomial
is independent of any separation between distinct words. -/
theorem Stationary.powerSum_bound (h : S.Stationary p μ) (test : C.Test p) (t : ℕ) :
    (powerSum μ t)^17 ≤ S.countBound t ^ 17 * ((4:ℝ)^16 *
      (S.b * (2 : ℝ)^t)^14) := by
  let g := fun i => ∑ j ∈ bins t, root (S.cellMass μ p t i j)
  let K := (4:ℝ)^16 * (S.b * (2 : ℝ)^t)^14
  have hk : 0 ≤ K := by unfold K; positivity
  have hg : ∀ i ∈ S.groups t, 0 ≤ g i :=
    fun i _ => sum_nonneg fun j _ => root_nonneg (S.cellMass_nonneg p μ t i j)
  have hm : powerSum μ t ≤ ∑ i ∈ S.groups t, g i := by
    unfold powerSum g dyadic
    rw [sum_comm (s := S.groups t)]
    refine sum_le_sum fun j _ => ?_
    rw [h.group_sum t j]
    exact root_sum_le fun i _ => S.cellMass_nonneg p μ t i j
  have hc := S.countBound_ge t
  have hu : ∑ i ∈ S.groups t, (g i)^17 ≤ (S.groups t).card * K := by
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul (S.groups t) (fun i => (g i)^17) K
        (fun _ hi => h.class_moment test (bins t))
  refine (pow_le_pow_left₀ (powerSum_nonneg μ t) hm 17).trans ((pow_sum_le hg).trans ?_)
  calc
    _ ≤ ((S.groups t).card : ℝ)^16 * ((S.groups t).card * K) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = ((S.groups t).card : ℝ)^17 * K := by ring
    _ ≤ S.countBound t ^ 17 * K :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 17) hk


end WeightedSpectrum.Four.System
