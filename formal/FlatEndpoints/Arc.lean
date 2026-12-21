import FlatEndpoints.Transform

/-! Every integer multiple of a compact null set misses an arc modulo one. -/

noncomputable section

open Real Filter Topology Set MeasureTheory Metric

namespace FlatEndpoints

open scoped Pointwise

def roll (q c x : ℝ) := Int.fract (q * x - c) - 1 / 2

theorem measurable_roll (q c : ℝ) : Measurable (roll q c) :=
  ((measurable_const.mul measurable_id).sub measurable_const).fract.sub measurable_const

theorem gap {K : Set ℝ} (hK : IsCompact K) (hv : volume K = 0) (q : ℝ) :
    ∃ c a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ x ∈ K, 2 * |roll q c x| ≤ 1 - a := by
  let B := q • K
  let S := B + Set.range ((↑) : ℤ → ℝ)
  have hcl : IsClosed S :=
    Int.isClosedEmbedding_coe_real.isClosed_range.add_left_of_isCompact (hK.smul q)
  have hvB : volume B = 0 := by
    rw [show B = q • K from rfl, Measure.addHaar_smul, hv, mul_zero]
  have hsub : S ⊆ ⋃ k : ℤ, (fun x : ℝ ↦ x + k) ⁻¹' B := by
    intro x hx
    obtain ⟨y, hy, _, ⟨k, rfl⟩, rfl⟩ := Set.mem_add.mp hx
    exact Set.mem_iUnion.mpr ⟨-k, by simpa using hy⟩
  have hn : volume S = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun k ↦ by
      rw [measure_preimage_add_right, hvB])
  have hc : Sᶜ.Nonempty := by
    by_contra! h
    have : S = univ := eq_univ_of_forall fun x ↦ by
      by_contra hx
      have hh : x ∈ Sᶜ := hx
      simp [h] at hh
    rw [this] at hn
    simp at hn
  obtain ⟨c, hmem⟩ := hc
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl c hmem
  refine ⟨c, min 1 (2 * e), by positivity, min_le_left _ _, ?_⟩
  intro x hx
  have hdist : ∀ k : ℤ, e ≤ |q * x - c - k| := by
    intro k
    by_contra! h
    have hxB : q * x ∈ B := Set.mem_smul_set.mpr ⟨x, hx, rfl⟩
    have hS : q * x + ((-k : ℤ) : ℝ) ∈ S :=
      Set.add_mem_add hxB (Set.mem_range_self (-k))
    apply hball _ hS
    rw [mem_ball, Real.dist_eq, Int.cast_neg]
    convert h using 2
    ring
  let t := q * x - c
  have hlo : e ≤ Int.fract t := by
    have hh := hdist ⌊t⌋
    change e ≤ |Int.fract t| at hh
    rwa [abs_of_nonneg (Int.fract_nonneg t)] at hh
  have hhi : e ≤ 1 - Int.fract t := by
    have hh := hdist (⌊t⌋ + 1)
    rw [Int.cast_add, Int.cast_one, ← sub_sub] at hh
    change e ≤ |Int.fract t - 1| at hh
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.fract_lt_one t).le)] at hh
    linarith
  change 2 * |Int.fract t - 1 / 2| ≤ _
  have hm : min 1 (2 * e) ≤ 2 * e := min_le_right _ _
  rcases le_total (Int.fract t - 1 / 2) 0 with h | h
  · rw [abs_of_nonpos h]
    linarith
  rw [abs_of_nonneg h]
  linarith

theorem roll_transform (μ : Measure ℝ) (q n : ℕ) (c : ℝ) :
    transform (μ.map (roll q c)) n =
      Complex.exp (frequency (-c - 1 / 2) * n) * transform μ ((q * n : ℕ) : ℂ) := by
  have hm : Continuous (fun x ↦ Complex.exp (frequency x * n)) := by
    unfold frequency
    fun_prop
  unfold transform
  rw [integral_map (measurable_roll q c).aemeasurable hm.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_const_mul (μ := μ) (Complex.exp (frequency (-c - 1 / 2) * n))
      (fun x ↦ Complex.exp (frequency x * ((q * n : ℕ) : ℂ))))
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨⌊(q : ℝ) * x - c⌋ * n, ?_⟩
  unfold frequency roll Int.fract
  push_cast
  ring

end FlatEndpoints
