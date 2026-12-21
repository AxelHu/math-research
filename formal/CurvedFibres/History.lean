import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith

/-!
# Comparing balls by revealing finite histories

The first coordinate records the labels and the randomness for the sparse
digits. The second coordinate is independent randomness for the main digits.
The functions of that randomness can depend on all labels. Equal histories
force the corresponding finite initial summands to agree when the same main
randomness is used. We do not condition on atoms of the infinite label law.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace CurvedFibres

variable {Y A H I : Type*} [NormedAddCommGroup Y]

theorem geometric_tail {f : ℕ → Y} {C t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hf : ∀ i, ‖f i‖ ≤ C * t ^ i) (m : ℕ) :
    ‖∑' j, f (j + m)‖ ≤ C * t ^ m * (1 - t)⁻¹ := by
  have hb (j : ℕ) : ‖f (j + m)‖ ≤ C * t ^ m * t ^ j := by
    rw [mul_assoc, ← pow_add, Nat.add_comm m]
    exact hf _
  have hs := (summable_geometric_of_lt_one ht ht').mul_left (C * t ^ m)
  have hf' := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hb hs
  refine (norm_tsum_le_tsum_norm hf').trans ?_
  simpa only [tsum_mul_left, tsum_geometric_of_lt_one ht ht'] using
    hf'.tsum_le_tsum hb hs

variable [CompleteSpace Y]

theorem geometric_prefix {f g : ℕ → Y} {C t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hf : ∀ i, ‖f i‖ ≤ C * t ^ i) (hg : ∀ i, ‖g i‖ ≤ C * t ^ i)
    {m : ℕ} (he : ∀ i < m, f i = g i) :
    dist (∑' i, f i) (∑' i, g i) ≤ 2 * (C * t ^ m * (1 - t)⁻¹) := by
  have hs := (summable_geometric_of_lt_one ht ht').mul_left C
  have hF := Summable.of_norm_bounded hs hf
  have hG := Summable.of_norm_bounded hs hg
  have hsum : ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range m, g i :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_range.mp hi)
  rw [← hF.sum_add_tsum_nat_add m, ← hG.sum_add_tsum_nat_add m, hsum,
    dist_add_left, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by
    rw [two_mul]
    exact add_le_add (geometric_tail ht ht' hf m) (geometric_tail ht ht' hg m))

variable [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]

/-- The two parts of the block expansion of the coded point. -/
structure Split (H A Y : Type*) [MeasurableSpace H] [MeasurableSpace A]
    [NormedAddCommGroup Y] [MeasurableSpace Y] where
  main : ℕ → H × A → Y
  sparse : ℕ → H → Y
  t : ℝ
  C : ℝ
  ht : 0 ≤ t
  ht' : t < 1
  hC : 0 ≤ C
  meas_main : ∀ i, Measurable (main i)
  meas_sparse : ∀ i, Measurable (sparse i)
  bound_main : ∀ i z, ‖main i z‖ ≤ C * t ^ i
  bound_sparse : ∀ i h, ‖sparse i h‖ ≤ C * t ^ i

namespace Split

variable (D : Split H A Y)

def mainPoint (z : H × A) : Y := ∑' i, D.main i z

def point (z : H × A) : Y := D.mainPoint z + ∑' i, D.sparse i z.1

def mainLaw (P : Measure A) (h : H) : Measure Y := P.map fun a => D.mainPoint (h, a)

theorem measurable_mainPoint : Measurable D.mainPoint := by
  refine measurable_of_tendsto_metrizable
    (f := fun n z => ∑ i ∈ Finset.range n, D.main i z)
    (fun n => Finset.measurable_sum _ fun i _ => D.meas_main i) ?_
  apply tendsto_pi_nhds.mpr
  intro z
  exact (Summable.of_norm_bounded ((summable_geometric_of_lt_one D.ht D.ht').mul_left D.C)
    (fun i => D.bound_main i z)).hasSum.tendsto_sum_nat

theorem measurable_point : Measurable D.point := by
  have hm : Measurable fun h => ∑' i, D.sparse i h := by
    refine measurable_of_tendsto_metrizable
      (f := fun n h => ∑ i ∈ Finset.range n, D.sparse i h)
      (fun n => Finset.measurable_sum _ fun i _ => D.meas_sparse i) ?_
    apply tendsto_pi_nhds.mpr
    intro h
    exact (Summable.of_norm_bounded ((summable_geometric_of_lt_one D.ht D.ht').mul_left D.C)
      (fun i => D.bound_sparse i h)).hasSum.tendsto_sum_nat
  exact D.measurable_mainPoint.add (hm.comp measurable_fst)

/-- Matching involves no estimate on measures, only equality of finitely
many summands driven by the same main randomness. -/
def Matches (d : H → I) (m : ℕ) : Prop :=
  ∀ h k, d k = d h → ∀ i < m,
    D.sparse i k = D.sparse i h ∧ ∀ a, D.main i (k, a) = D.main i (h, a)

def enlargement : ℝ := 1 + 4 * D.C * (1 - D.t)⁻¹

theorem history_ball (Λ : Measure H) (P : Measure A) [SFinite P]
    {d : H → I} {m : ℕ} (hd : D.Matches d m)
    {r : ℝ} (hr : D.t ^ m ≤ r) (h : H) (a : A) :
    Λ {k | d k = d h} * D.mainLaw P h (closedBall (D.mainPoint (h, a)) r) ≤
      (Λ.prod P).map D.point (closedBall (D.point (h, a)) (D.enlargement * r)) := by
  have hm : Measurable fun b => D.mainPoint (h, b) :=
    D.measurable_mainPoint.comp measurable_prodMk_left
  rw [mainLaw, Measure.map_apply hm measurableSet_closedBall,
    Measure.map_apply D.measurable_point measurableSet_closedBall, ← Measure.prod_prod]
  apply measure_mono
  rintro ⟨k,b⟩ ⟨hk,hb⟩
  have h₁ := geometric_prefix D.ht D.ht' (fun i => D.bound_main i (k,b))
    (fun i => D.bound_main i (h,b)) (m := m) (fun i hi => (hd h k hk i hi).2 b)
  have h₂ := geometric_prefix D.ht D.ht' (fun i => D.bound_sparse i k)
    (fun i => D.bound_sparse i h) (m := m) (fun i hi => (hd h k hk i hi).1)
  have h₃ : dist (D.mainPoint (h,b)) (D.mainPoint (h,a)) ≤ r := hb
  apply mem_closedBall.mpr
  refine (dist_add_add_le _ _ _ _).trans (add_le_add
    ((dist_triangle _ (D.mainPoint (h,b)) _).trans (add_le_add h₁ h₃)) h₂) |>.trans ?_
  have ht : 0 ≤ (1 - D.t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr D.ht'.le)
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr D.hC) ht
  unfold enlargement
  linarith

end Split

end CurvedFibres
