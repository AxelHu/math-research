import WeightedSpectrum.AffineEntropy
import WeightedSpectrum.AffineStrong

/-! The true spatial upper Rényi dimension lies strictly below the
finite-product variational values, uniformly in every positive length.
The supremum is over laws on maps, with their merged reference masses. -/

noncomputable section
namespace WeightedSpectrum.Affine.Example
open Filter MeasureTheory Letter

theorem separated : model.b < model.a^2 := by decide

private theorem exact_overlap_of (S : System) :
    ∃ u ∈ S.level 2, ∃ v ∈ S.level 2, u ≠ v ∧ S.output u = S.output v := by
  obtain ⟨hu, hv⟩ := S.overlap_valid
  refine ⟨[high 1, low 0], (S.level_iff (n := 2) (w := [high 1, low 0])).mpr ⟨hu, rfl⟩,
    [high 0, low 1], (S.level_iff (n := 2) (w := [high 0, low 1])).mpr ⟨hv, rfl⟩, by decide, ?_⟩
  exact S.output_eq_iff.mpr (fun x _ => S.overlap x)

theorem exact_overlap :
    ∃ u ∈ model.level 2, ∃ v ∈ model.level 2, u ≠ v ∧ model.output u = model.output v :=
  exact_overlap_of model

theorem infimum_floor :
    model.lowerFloor α ≤ sInf (model.strong α '' Set.Ioi 0) := by
  have hn : (model.strong α '' Set.Ioi 0).Nonempty :=
    ⟨_, 1, Nat.zero_lt_one, rfl⟩
  refine le_csInf hn ?_
  rintro _ ⟨n, hn', rfl⟩
  exact (model.strong_bounds coprime separated square positive small hn').1

theorem floor_strict : 11/16 < model.lowerFloor α :=
  model.lowerFloor_lt positive small lower

theorem strong_every {n : ℕ} (hn : 0 < n) :
    model.lowerFloor α ≤ model.strong α n ∧ model.strong α n ≤ 1 :=
  model.strong_bounds coprime separated square positive small hn

theorem strong_liminf : model.lowerFloor α ≤ liminf (model.strong α) atTop := by
  have he : ∀ᶠ n : ℕ in atTop,
      model.lowerFloor α ≤ model.strong α n ∧ model.strong α n ≤ 1 :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hn => strong_every hn
  exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop
    (he.mono fun _ h => h.2)) (he.mono fun _ h => h.1)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem uniform_gap (h : model.Stationary α μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n → upperDimension μ + ε ≤ model.strong α n := by
  refine ⟨model.lowerFloor α - 11/16, sub_pos.mpr floor_strict, fun n hn => ?_⟩
  exact le_trans (by linarith only [spatial_upper h]) (strong_every hn).1

theorem infimum_gap (h : model.Stationary α μ) :
    upperDimension μ < sInf (model.strong α '' Set.Ioi 0) :=
  lt_of_le_of_lt (spatial_upper h) (floor_strict.trans_le infimum_floor)

theorem dimension_gap (h : model.Stationary α μ) :
    upperDimension μ < liminf (model.strong α) atTop :=
  lt_of_le_of_lt (spatial_upper h) (floor_strict.trans_le strong_liminf)

end WeightedSpectrum.Affine.Example
