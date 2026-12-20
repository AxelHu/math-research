import ConditionalPowers.OriginalReturnDyadic

/-! The lower box estimate at *all* sufficiently fine dyadic meshes.
A sequence of cheaper covers would force finite Hausdorff measure
strictly below the Hausdorff dimension. -/

noncomputable section
open Set Real Metric MeasureTheory Measure Filter Topology
open scoped Classical ENNReal NNReal
namespace ConditionalPowers.OriginalReturnInformation
open BoxProducts

variable {Y : Type} [MetricSpace Y]

def meshCover (s : Set Y) (m n : ℕ) : Prop :=
  ∃ A : Fin n → Set Y, s ⊆ ⋃ i, A i ∧ ∀ i, ediam (A i) ≤ radius m

def meshCount (s : Set Y) (m : ℕ) := sInf {n | meshCover s m n}

theorem mesh_floor [MeasurableSpace Y] [BorelSpace Y] {s : Set Y} {q : ℝ≥0}
    (hq : (q : ℝ≥0∞) < dimH s) :
    ∀ᶠ m : ℕ in atTop, ∀ n, meshCover s m n → (radius m)^(-(q : ℝ)) ≤ (n : ℝ≥0∞) := by
  by_contra fail
  have bad (i : ℕ) : ∃ m : ℕ, i ≤ m ∧ ∃ n : ℕ, ∃ A : Fin n → Set Y,
      s ⊆ ⋃ j, A j ∧ (∀ j, ediam (A j) ≤ radius m) ∧
        (n : ℝ≥0∞) < (radius m)^(-(q : ℝ)) := by
    by_contra! none
    apply fail
    filter_upwards [eventually_ge_atTop i] with m hm
    rintro n ⟨A,ha,hd⟩
    exact none m hm n A ha hd
  choose m hm n A ha hd count using bad
  have grows : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have zero : Tendsto radius atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have bound := hausdorffMeasure_le_liminf_sum (q : ℝ) s (radius ∘ m) (zero.comp grows) A
    (Eventually.of_forall hd) (Eventually.of_forall ha)
  have cheap : ∀ᶠ i in atTop, (∑ j, ediam (A i j) ^ (q : ℝ)) ≤ (1 : ℝ≥0∞) := by
    refine Eventually.of_forall fun i => ?_
    calc
      _ ≤ ∑ _ : Fin (n i), (radius (m i)) ^ (q : ℝ) :=
        Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (hd i j) q.2
      _ = (n i : ℝ≥0∞) * (radius (m i)) ^ (q : ℝ) := by simp
      _ ≤ (radius (m i)) ^ (-(q : ℝ)) * (radius (m i)) ^ (q : ℝ) :=
        mul_le_mul_left (count i).le _
      _ = 1 := by
        rw [← ENNReal.rpow_add _ _ (radius_pos _).ne' (radius_finite _),neg_add_cancel,
          ENNReal.rpow_zero]
  have c := liminf_le_liminf cheap
  rw [liminf_const] at c
  rw [hausdorffMeasure_of_lt_dimH hq] at bound
  exact ENNReal.one_ne_top (top_unique (bound.trans c))

end ConditionalPowers.OriginalReturnInformation
