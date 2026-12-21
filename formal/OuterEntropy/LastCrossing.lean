import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Real

/-! Reverse last crossings. The finite last index is chosen separately at each point;
there need not be a last index in the infinite union. -/

open Set MeasureTheory Filter
open scoped BigOperators Topology

namespace OuterEntropy.LastCrossing

variable {Ω : Type*}

/-- All crossings at times in the inclusive interval [0,N]. -/
def window (B : ℕ → Set Ω) (N : ℕ) : Set Ω :=
  ⋃ k : Fin (N + 1), B k.val

/-- The crossing at k survives if no strictly later crossing occurs by N. -/
def lastPiece (B : ℕ → Set Ω) (N k : ℕ) : Set Ω :=
  B k \ ⋃ j : {j : ℕ // k < j ∧ j ≤ N}, B j.val

theorem lastPiece_measurable (D : ℕ → MeasurableSpace Ω) (hD : Antitone D)
    (B : ℕ → Set Ω) (hB : ∀ k, MeasurableSet[D k] (B k)) (N k : ℕ) :
    MeasurableSet[D k] (lastPiece B N k) := by
  letI : MeasurableSpace Ω := D k
  exact (hB k).diff (MeasurableSet.iUnion fun j => (hD j.property.1.le) _ (hB j.val))

theorem lastPiece_pairwise (B : ℕ → Set Ω) (N : ℕ) :
    Pairwise (Function.onFun Disjoint (fun k : Fin (N + 1) => lastPiece B N k.val)) := by
  have aux {i j : Fin (N + 1)} (hlt : i < j) :
      Disjoint (lastPiece B N i.val) (lastPiece B N j.val) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (mem_iUnion.mpr ⟨⟨j.val, hlt, Nat.le_of_lt_succ j.isLt⟩, hy.1⟩)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux h
  · exact (aux h).symm

theorem window_eq_iUnion_lastPiece (B : ℕ → Set Ω) (N : ℕ) :
    window B N = ⋃ k : Fin (N + 1), lastPiece B N k.val := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    let P : ℕ → Prop := fun j => x ∈ B j
    let t := Nat.findGreatest P N
    refine mem_iUnion.mpr ⟨⟨t, Nat.lt_succ_of_le (Nat.findGreatest_le (P := P) N)⟩,
      Nat.findGreatest_spec (P := P) (Nat.le_of_lt_succ k.isLt) hk, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact Nat.findGreatest_is_greatest (P := P) j.property.1 j.property.2 hj
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨k, hk.1⟩

variable {m : MeasurableSpace Ω} (μ ν : Measure Ω) [IsFiniteMeasure ν]
    (A : Set Ω) (D : ℕ → MeasurableSpace Ω) (hsub : ∀ k, D k ≤ m) (hD : Antitone D)
    (B : ℕ → Set Ω) (hB : ∀ k, MeasurableSet[D k] (B k)) (c : ℝ) (hc : 0 ≤ c)
    (hlocal : ∀ k E, MeasurableSet[D k] E → E ⊆ B k → μ.real (A ∩ E) ≤ c * ν.real E)

include hsub hD hB hlocal

/-- Finite-horizon estimate, keeping the actual mass of the union on the right. -/
theorem finite_bound (N : ℕ) :
    μ.real (A ∩ window B N) ≤ c * ν.real (window B N) := by
  classical
  let P := fun k : Fin (N + 1) => lastPiece B N k.val
  have hm (k : Fin (N + 1)) : MeasurableSet[D k.val] (P k) :=
    lastPiece_measurable D hD B hB N k.val
  have hw : window B N = ⋃ k, P k := window_eq_iUnion_lastPiece B N
  rw [hw, inter_iUnion]
  calc
    μ.real (⋃ k, A ∩ P k) ≤ ∑ k, μ.real (A ∩ P k) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ k, c * ν.real (P k) :=
      Finset.sum_le_sum fun k _ => hlocal k.val (P k) (hm k) (fun _ hx => hx.1)
    _ = c * ∑ k, ν.real (P k) := (Finset.mul_sum ..).symm
    _ = c * ν.real (⋃ k, P k) := by
      rw [measureReal_iUnion_fintype (lastPiece_pairwise B N) (fun k => hsub k.val _ (hm k))]

variable [IsFiniteMeasure μ]
include hc

/-- Countable-horizon estimate obtained by continuity from below, not by assuming that
each path with a crossing has a final crossing. It applies in particular to a probability μ
and a measurable A, although neither normalization nor measurability of A is needed. -/
theorem countable_bound :
    μ.real (A ∩ ⋃ k, B k) ≤ c * ν.real univ := by
  let S := fun N => A ∩ window B N
  have mono : Monotone S := by
    intro N M hNM x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx.2
    exact ⟨hx.1, mem_iUnion.mpr
      ⟨⟨k.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ k.isLt).trans hNM)⟩, hk⟩⟩
  have hcov : (⋃ N, S N) = A ∩ ⋃ k, B k := by
    ext x
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := mem_iUnion.mp hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hN.2
      exact ⟨hN.1, mem_iUnion.mpr ⟨k.val, hk⟩⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hb
      exact mem_iUnion.mpr ⟨k, ha, mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_self k⟩, hk⟩⟩
  rw [← hcov]
  apply le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) mono))
  intro N
  exact (finite_bound μ ν A D hsub hD B hB c hlocal N).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hc)

end OuterEntropy.LastCrossing
