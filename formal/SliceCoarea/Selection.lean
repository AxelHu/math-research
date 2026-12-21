import SliceCoarea.Null
import Mathlib.Tactic.Linarith

/-! Select high-density compact sets with no loss in the diameter constant.
Enlargements are used exclusively to show that the omitted portion is null. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X ι : Type*} [MetricSpace X] {d : ℝ}

theorem ediam_ball_bound {s : Set X} (hs : IsCompact s) (z : X) :
    ediam (closedBall z (3 * diam s)) ≤ ENNReal.ofReal 6 * ediam s := by
  refine ediam_le ?_
  intro x hx y hy
  have h : dist x y ≤ 6 * diam s := by
    calc
      _ ≤ dist x z + dist y z := dist_triangle_right x y z
      _ ≤ 6 * diam s := by linarith [mem_closedBall.mp hx, mem_closedBall.mp hy]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
    show ENNReal.ofReal (diam s) = ediam s from
      ENNReal.ofReal_toReal hs.isBounded.ediam_ne_top] at he
  rw [edist_dist]
  exact he

/-- A family has high density at x if there are arbitrarily small high-mass
members containing x. The source geometry supplies the chosen family. -/
def FineAt (B : ι → Set X) (t : Set ι) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ i ∈ t, x ∈ B i ∧ diam (B i) < ε

variable [MeasurableSpace X] [BorelSpace X] [Countable ι]
  {μ : Measure X} [IsFiniteMeasure μ] {s U : Set X} {B : ι → Set X} {K : ℝ≥0∞}

theorem first_selection (hd : 0 < d) (hk : K ≠ ∞)
    (hc : ∀ i, IsCompact (B i)) (t : Set ι)
    (ht : ∀ i ∈ t, B i ⊆ U ∧ (B i).Nonempty ∧ ediam (B i) ^ d ≤ K * μ (B i))
    (R : ℝ) (hR : ∀ i ∈ t, diam (B i) ≤ R)
    (hf : ∀ x ∈ s, FineAt B t x) :
    ∃ u ⊆ t, μH[d] (s \ ⋃ i : u, B i) = 0 ∧
      ∑' i : u, ediam (B i) ^ d ≤ K * μ U := by
  classical
  obtain ⟨u, hut, hdis, hu⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    B t (fun i => diam (B i)) 2 one_lt_two (fun _ _ => diam_nonneg) R hR
    (fun i hi => (ht i hi).2.1)
  have hsum : ∑' i : u, ediam (B i) ^ d ≤ K * μ U := by
    calc
      _ ≤ ∑' i : u, K * μ (B i) :=
        ENNReal.tsum_le_tsum (fun i => (ht i (hut i.property)).2.2)
      _ = K * μ (⋃ i ∈ u, B i) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion (to_countable u) hdis
          (fun i _ => (hc i).measurableSet)]
      _ ≤ _ := mul_le_mul_right (measure_mono
        (iUnion₂_subset fun i hi => (ht i (hut hi)).1)) K
  refine ⟨u, hut, ?_, hsum⟩
  have hcenter : ∀ i : u, ∃ z, z ∈ B i := fun i => (ht i (hut i.property)).2.1
  choose z hz using hcenter
  let A (i : u) := closedBall (z i) (3 * diam (B i))
  have hsumA : ∑' i, ediam (A i) ^ d ≠ ∞ := by
    have he : ∑' i, ediam (A i) ^ d ≤
        (ENNReal.ofReal 6) ^ d * ∑' i : u, ediam (B i) ^ d := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro i
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hd.le]
      exact ENNReal.rpow_le_rpow (ediam_ball_bound (hc i) (z i)) hd.le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hd.le ENNReal.ofReal_ne_top)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hk (measure_ne_top μ U)) hsum)) he
  refine null_of_tail_covers hd A hsumA ?_
  intro w x hx
  have hopen : IsOpen (⋃ i ∈ w, B (i : u))ᶜ :=
    (w.finite_toSet.isClosed_biUnion (f := fun i : u => B i)
      (fun i _ => (hc i).isClosed)).isOpen_compl
  have hxw : x ∈ (⋃ i ∈ w, B (i : u))ᶜ := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
    exact hx.2 (mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨ε, hpos, hball⟩ := Metric.isOpen_iff.mp hopen x hxw
  obtain ⟨i, hi, hxi, hiε⟩ := hf x hx.1 ε hpos
  obtain ⟨j, hj, ⟨y, hyi, hyj⟩, hij⟩ := hu i hi
  let b : u := ⟨j, hj⟩
  have hy : dist y x ≤ diam (B i) := dist_le_diam_of_mem (hc i).isBounded hyi hxi
  have hbw : b ∉ w := by
    intro hw
    exact hball (mem_ball.mpr (hy.trans_lt hiε)) (mem_iUnion₂.mpr ⟨b, hw, hyj⟩)
  refine mem_iUnion.mpr ⟨⟨b, hbw⟩, mem_closedBall.mpr ?_⟩
  have hyz : dist y (z b) ≤ diam (B j) :=
    dist_le_diam_of_mem (hc j).isBounded hyj (hz b)
  change dist x (z b) ≤ 3 * diam (B j)
  rw [dist_comm] at hy
  linarith [dist_triangle x y (z b)]

end SliceCoarea
