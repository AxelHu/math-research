import CriticalNullity.Grid
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-! A finite Borel cover of a probability space gives a collision
lower bound for the integral of a ball mass. The centres of the
covering balls may lie outside the probability space. -/

open Finset MeasureTheory Metric
noncomputable section

namespace CriticalNullity

/-- For closed balls of radius r use d = 2 * r. -/
structure Cover (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] (d : ℝ) (N : ℕ) where
  sets : Fin N → Set X
  measurable : ∀ i, MeasurableSet (sets i)
  covers : ⋃ i, sets i = Set.univ
  diameter : ∀ i, ∀ x ∈ sets i, ∀ y ∈ sets i, dist x y ≤ d

namespace Cover

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {d : ℝ} {N : ℕ}

def balls [OpensMeasurableSpace X] (r : ℝ) (centre : Fin N → X)
    (h : ∀ x, ∃ i, dist x (centre i) ≤ r) : Cover X (2 * r) N where
  sets i := closedBall (centre i) r
  measurable _ := measurableSet_closedBall
  covers := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (h x)
  diameter := by
    intro i x hx y hy
    rw [two_mul]
    exact (dist_triangle_right x y (centre i)).trans (add_le_add hx hy)

variable (P : Cover X d N)

def cell := disjointed P.sets

lemma measurable_cell (i : Fin N) : MeasurableSet (P.cell i) := by
  rw [cell, disjointed_eq_inter_compl]
  exact (P.measurable i).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (P.measurable j).compl)

lemma exhaustive : ⋃ i, P.cell i = Set.univ := by
  rw [cell, iUnion_disjointed, P.covers]

lemma small (i : Fin N) {x : X} (hx : x ∈ P.cell i) : P.cell i ⊆ closedBall x d :=
  fun y hy => mem_closedBall.mpr
    (P.diameter i y (disjointed_subset P.sets i hy) x (disjointed_subset P.sets i hx))

variable (μ : Measure X) [IsProbabilityMeasure μ]

def leaf (i : Fin N) : X → ℝ :=
  (P.cell i).indicator fun _ => μ.real (P.cell i)

def hit (x : X) : ℝ := ∑ i, P.leaf μ i x

lemma hit_le (x : X) : P.hit μ x ≤ μ.real (closedBall x d) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, P.cell i by
    rw [P.exhaustive]; exact Set.mem_univ _)
  rw [hit, sum_eq_single i]
  · rw [leaf, Set.indicator_of_mem hi]
    exact measureReal_mono (P.small i hi)
  · intro j _ hj
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (disjoint_disjointed P.sets hj.symm) hi) _
  · simp

lemma leaf_integrable (i : Fin N) : Integrable (P.leaf μ i) μ :=
  (integrable_const _).indicator (P.measurable_cell i)

lemma hit_integrable : Integrable (P.hit μ) μ :=
  integrable_finset_sum univ fun i _ => P.leaf_integrable μ i

lemma hit_integral : (∫ x, P.hit μ x ∂μ) = ∑ i, μ.real (P.cell i) ^ 2 := by
  unfold hit
  rw [integral_finset_sum _ (fun i _ => P.leaf_integrable μ i)]
  apply sum_congr rfl
  intro i _
  rw [leaf, integral_indicator_const _ (P.measurable_cell i), smul_eq_mul, sq]

/-- No assumption of positive mass on every part of the cover. -/
theorem collision_lower : 1 ≤ (N : ℝ) * ∫ x, P.hit μ x ∂μ := by
  have hs : (∑ i, μ.real (P.cell i)) = 1 := by
    rw [← measureReal_iUnion_fintype (μ := μ) (f := P.cell)
      (disjoint_disjointed P.sets) P.measurable_cell,
      P.exhaustive, probReal_univ]
  rw [P.hit_integral]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1 : ℝ))
    (fun i => μ.real (P.cell i))
  simpa only [one_mul, one_pow, hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hc

end Cover

end CriticalNullity
