import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The product estimate in the last section. The exceptional parameter set
need not have small packing or box dimension. We work at a fixed mesh
of the outer Hausdorff construction, then take the supremum over meshes.
-/

namespace ProductFibres

open Set MeasureTheory Measure Metric Module
open scoped ENNReal NNReal

variable {k : ℕ} {X Y : Type*} [MetricSpace X]

def cube (k B : ℕ) : Set (Fin k → ℝ) := {z | ∀ i, |z i| ≤ B}

theorem cube_grid (k B : ℕ) (r : ℝ≥0∞) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ n : ℕ, ∃ a : (Fin k → Fin n) → Set (Fin k → ℝ),
    cube k B ⊆ ⋃ i, a i ∧ (∀ i, ediam (a i) ≤ r) ∧
      (n : ℝ≥0∞) * r ≤ (2 * (B : ℝ≥0∞) + 2) := by
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top hr'
  let d := r.toReal
  have hd : 0 < d := ENNReal.toReal_pos hr.ne' hf
  have hd' : d ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hr'
  let z := (2 * (B : ℝ) + 1) / d
  have hz : 0 < z := div_pos (by positivity) hd
  let n := ⌈z⌉₊
  let a : (Fin k → Fin n) → Set (Fin k → ℝ) := fun f =>
    {x | ∀ i, (f i : ℕ) ≤ (x i + B) / d ∧ (x i + B) / d < (f i : ℕ) + 1}
  refine ⟨n, a, ?_, ?_, ?_⟩
  · intro x hx
    have h (i : Fin k) := abs_le.mp (hx i)
    let f : Fin k → Fin n := fun i =>
      ⟨⌊(x i + B) / d⌋₊, Nat.floor_lt_ceil_of_lt_of_pos
        ((div_lt_div_iff_of_pos_right hd).mpr (by linarith [(h i).2])) hz⟩
    refine mem_iUnion.mpr ⟨f, fun i => ⟨?_, Nat.lt_floor_add_one _⟩⟩
    exact Nat.floor_le (div_nonneg (by linarith [(h i).1]) hd.le)
  · intro f
    refine ediam_le fun x hx y hy => edist_pi_le_iff.mpr fun i => ?_
    rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal hf, Real.dist_eq]
    apply abs_le.mpr
    have a₁ := (le_div_iff₀ hd).mp (hx i).1
    have a₂ := (div_lt_iff₀ hd).mp (hx i).2
    have b₁ := (le_div_iff₀ hd).mp (hy i).1
    have b₂ := (div_lt_iff₀ hd).mp (hy i).2
    change -d ≤ x i - y i ∧ x i - y i ≤ d
    constructor <;> linarith
  · rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hf)
      (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have ht : (n : ℝ) < z + 1 := Nat.ceil_lt_add_one hz.le
    have ez : z * d = 2 * (B : ℝ) + 1 := div_mul_cancel₀ _ hd.ne'
    change (n : ℝ) * d ≤ 2 * (B : ℝ) + 2
    linarith [mul_lt_mul_of_pos_right ht hd]

variable [MeasurableSpace X] [BorelSpace X]

/-- At a fixed cutoff mesh the cost of a single product cell is
controlled by the diameter of its base. -/
theorem grid_cost (s : Set X) (k B : ℕ) (u : ℝ≥0) (hu : 0 < u) (ε : ℝ≥0∞)
    (he : 0 < ε) (hs : ediam s ≤ min ε 1) :
    OuterMeasure.mkMetric'.pre (fun a : Set (X × (Fin k → ℝ)) =>
      ediam a ^ ((k : ℝ) + u)) ε (s ×ˢ cube k B) ≤
      ediam s ^ (u : ℝ) * (2 * (B : ℝ≥0∞) + 2) ^ k := by
  let ν := OuterMeasure.mkMetric'.pre (fun a : Set (X × (Fin k → ℝ)) =>
    ediam a ^ ((k : ℝ) + u)) ε
  by_cases hr : ediam s = 0
  · obtain h | h := s.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨x, hx⟩ := h
    let f : (Fin k → ℝ) → X × (Fin k → ℝ) := fun z => (x, z)
    have hm : s ×ˢ cube k B ⊆ range f := by
      rintro ⟨y, z⟩ ⟨hy, _⟩
      have heq : x = y := edist_eq_zero.mp <| nonpos_iff_eq_zero.mp <| (edist_le_ediam_of_mem hx hy).trans hr.le
      exact ⟨z, Prod.ext heq rfl⟩
    have hf : dimH (range f) ≤ (k : ℝ≥0∞) := by
      have hL : LipschitzWith (max 0 1) f :=
        (LipschitzWith.const x).prodMk LipschitzWith.id
      simpa only [Real.dimH_univ_eq_finrank, finrank_pi, Fintype.card_fin]
        using hL.dimH_range_le
    have hs0 := (dimH_mono hm).trans hf
    have hu' : (k : ℝ≥0∞) < ↑((k : ℝ≥0) + u) := by
      rw [← ENNReal.coe_natCast, ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right _ hu
    have hv := hausdorffMeasure_of_dimH_lt (hs0.trans_lt hu')
    rw [NNReal.coe_add, NNReal.coe_natCast, hausdorffMeasure,
      ← Measure.toOuterMeasure_apply, Measure.mkMetric_toOuterMeasure,
      OuterMeasure.mkMetric, OuterMeasure.mkMetric'] at hv
    have hj : ν ≤ ⨆ t > 0, OuterMeasure.mkMetric'.pre
        (fun a : Set (X × (Fin k → ℝ)) => ediam a ^ ((k : ℝ) + u)) t :=
      le_iSup₂_of_le ε he le_rfl
    exact (hj _).trans (hv.le.trans (zero_le _))
  obtain ⟨n, a, ha, hd, hn⟩ := cube_grid k B (ediam s)
    (pos_iff_ne_zero.mpr hr) (le_min_iff.mp hs).2
  let w (i : Fin k → Fin n) := s ×ˢ a i
  have ho : s ×ˢ cube k B ⊆ ⋃ i, w i := by
    rw [← Set.prod_iUnion]
    exact Set.prod_mono Subset.rfl ha
  have hp (i : Fin k → Fin n) : ν (w i) ≤ ediam s ^ ((k : ℝ) + u) := by
    have hi : ediam (w i) ≤ ediam s := by
      refine ediam_le fun x hx y hy => ?_
      rw [Prod.edist_eq]
      exact max_le (edist_le_ediam_of_mem hx.1 hy.1)
        ((edist_le_ediam_of_mem hx.2 hy.2).trans (hd i))
    exact (OuterMeasure.mkMetric'.pre_le <| hi.trans (le_min_iff.mp hs).1).trans
      (ENNReal.rpow_le_rpow hi (by positivity))
  calc
    _ ≤ ∑ i, ν (w i) := (measure_mono ho).trans (measure_iUnion_fintype_le ν w)
    _ ≤ ∑ _i : Fin k → Fin n, ediam s ^ ((k : ℝ) + u) := Finset.sum_le_sum fun i _ => hp i
    _ = ediam s ^ (u : ℝ) * ((n : ℝ≥0∞) * ediam s) ^ k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        ENNReal.rpow_natCast, mul_pow]
      ac_rfl
    _ ≤ _ := by gcongr


theorem product_null (s : Set X) (k B : ℕ) (u : ℝ≥0)
    (hs : dimH s < ↑u) : μH[(k : ℝ) + u] (s ×ˢ cube k B) = 0 := by
  have hu : 0 < u := ENNReal.coe_pos.mp ((zero_le _).trans_lt hs)
  have hs0 := hausdorffMeasure_of_dimH_lt hs
  rw [hausdorffMeasure, ← Measure.toOuterMeasure_apply, Measure.mkMetric_toOuterMeasure] at hs0
  rw [hausdorffMeasure, ← Measure.toOuterMeasure_apply, Measure.mkMetric_toOuterMeasure,
    OuterMeasure.mkMetric, OuterMeasure.mkMetric']
  simp only [OuterMeasure.iSup_apply, ← nonpos_iff_eq_zero, iSup_le_iff]
  intro ε he
  let C : ℝ≥0∞ := (2 * (B : ℝ≥0∞) + 2) ^ k
  have hC : C ≠ 0 := by unfold C; positivity
  have hCf : C ≠ ∞ := by unfold C; finiteness
  let ν := OuterMeasure.mkMetric'.pre (fun a : Set (X × (Fin k → ℝ)) =>
    ediam a ^ ((k : ℝ) + u)) ε
  let τ : OuterMeasure X :=
    C⁻¹ • OuterMeasure.map Prod.fst (OuterMeasure.restrict (Prod.snd ⁻¹' cube k B) ν)
  have hw (t : Set X) : τ t = C⁻¹ * ν (t ×ˢ cube k B) := by
    unfold τ
    rw [OuterMeasure.smul_apply, OuterMeasure.map_apply, OuterMeasure.restrict_apply]
    rfl
  have hm : τ ≤ OuterMeasure.mkMetric'.pre (fun a : Set X => ediam a ^ (u : ℝ)) (min ε 1) := by
    apply OuterMeasure.mkMetric'.le_pre.mpr
    intro t ht
    rw [hw]
    rw [← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff hC hCf]
    exact grid_cost t k B u hu ε he ht
  have hτ : τ ≤ OuterMeasure.mkMetric (fun r => r ^ (u : ℝ)) :=
    hm.trans <| le_iSup₂_of_le (min ε 1) (lt_min he zero_lt_one) le_rfl
  have h := (hτ s).trans hs0.le
  rw [hw] at h
  rw [← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff hC hCf, zero_mul] at h
  exact h

/-- The Euclidean-factor product estimate with no restrictions
on the packing dimension, compactness or measurability of the base. -/
theorem dimH_prod_real (s : Set X) (k : ℕ) :
    dimH (s ×ˢ (univ : Set (Fin k → ℝ))) ≤ dimH s + k := by
  apply dimH_le
  intro d hd
  by_contra! hf
  let u : ℝ≥0 := d - k
  have hu : dimH s < ↑u := by
    rw [show u = d - k by rfl, ENNReal.coe_sub, ENNReal.coe_natCast]
    exact lt_tsub_iff_right.mpr hf
  have hdk : (k : ℝ≥0) ≤ d := ENNReal.coe_le_coe.mp <| by
    rw [ENNReal.coe_natCast]
    exact le_trans le_add_self hf.le
  have he : (d : ℝ) = k + (u : ℝ) := by
    unfold u
    rw [NNReal.coe_sub hdk, NNReal.coe_natCast]
    ring
  have ht : (univ : Set (Fin k → ℝ)) = ⋃ B : ℕ, cube k B := by
    refine Subset.antisymm (fun x _ => mem_iUnion.mpr ⟨⌈‖x‖⌉₊, ?_⟩) (subset_univ _)
    intro i
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans (Nat.le_ceil ‖x‖)
  rw [he, ht, Set.prod_iUnion, measure_iUnion_null (fun B => product_null s k B u hu)] at hd
  exact ENNReal.zero_ne_top hd

/-- Countably many Lipschitz parameterizations on variable domains
over a zero-dimensional parameter set cost only the free dimensions. -/
theorem chart_union [EMetricSpace Y] {ι : Type*} [Countable ι]
    (s : Set X) (hs : dimH s = 0)
    (a : ι → Set (X × (Fin k → ℝ))) (f : ι → (X × (Fin k → ℝ)) → Y)
    (ha : ∀ i, a i ⊆ s ×ˢ univ) (h : ∀ i, ∃ C, LipschitzOnWith C (f i) (a i)) :
    dimH (⋃ i, f i '' a i) ≤ k := by
  rw [dimH_iUnion]
  apply iSup_le
  intro i
  obtain ⟨C, hC⟩ := h i
  exact (hC.dimH_image_le).trans <| (dimH_mono (ha i)).trans <|
    (dimH_prod_real s k).trans (by simp [hs])

end ProductFibres
