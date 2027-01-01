import SurvivalEstimate
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory

variable {S I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]

/-- A measure family following the same branches as the height chain.
    The expansion hypothesis is needed only on compact sets. -/
structure Images (P : Chain S I) (H : S → ℝ) (μ : S → Measure X)
    (ν : Measure X) where
  act : S → I → X → X
  cont : ∀ s i, Continuous (act s i)
  push : ∀ s E, MeasurableSet E →
    (μ s).real E = ∑ i, P.p s i * (μ (P.move s i)).real (act s i ⁻¹' E)
  expand : ∀ s i K, IsCompact K →
    ν.real (act s i '' K) ≤
      (P.p s i * Real.exp (H (P.move s i) - H s)) * ν.real K

namespace Images

variable {P : Chain S I} {H : S → ℝ} {μ : S → Measure X} {ν : Measure X}
    (T : Images P H μ ν)

def cover (K : Set X) : ℕ → S → Set X
  | 0 => fun s => if 0 < H s then ∅ else K
  | n+1 => fun s => if 0 < H s then
      ⋃ i, T.act s i '' (cover K n (P.move s i)) else K

theorem compact {K : Set X} (hK : IsCompact K) (n : ℕ) (s : S) :
    IsCompact (T.cover K n s) := by
  induction n generalizing s with
  | zero =>
    simp only [cover]
    split
    · exact isCompact_empty
    · exact hK
  | succ n ih =>
    simp only [cover]
    split
    · exact isCompact_iUnion fun i => (ih _).image (T.cont s i)
    · exact hK

theorem volume {K : Set X} (hK : IsCompact K) (n : ℕ) (s : S) :
    ν.real (T.cover K n s) ≤ Real.exp (-H s) * ν.real K := by
  have zero (t : S) (ht : ¬ 0 < H t) :
      ν.real K ≤ Real.exp (-H t) * ν.real K :=
    le_mul_of_one_le_left measureReal_nonneg (Real.one_le_exp_iff.mpr (by linarith))
  induction n generalizing s with
  | zero =>
    simp only [cover]
    split
    · simpa only [measureReal_empty] using mul_nonneg (Real.exp_pos (-H s)).le
        (measureReal_nonneg (μ := ν) (s := K))
    · exact zero s ‹_›
  | succ n ih =>
    simp only [cover]
    split
    next =>
      apply (measureReal_iUnion_fintype_le _).trans
      calc
        _ ≤ ∑ i, P.p s i * (Real.exp (-H s) * ν.real K) := by
          apply sum_le_sum
          intro i _
          let t := P.move s i
          have k := mul_le_mul_of_nonneg_left (ih t)
            (mul_nonneg (P.nonneg s i) (Real.exp_pos (H t - H s)).le)
          apply ((T.expand s i _ (T.compact hK n t)).trans k).trans_eq
          rw [mul_assoc (P.p s i), ← mul_assoc (Real.exp _), ← Real.exp_add,
            show H t - H s + -H t = -H s by ring]
        _ = _ := by rw [← sum_mul, P.total, one_mul]
    next ht => exact zero s ht

theorem loss [∀ s, IsProbabilityMeasure (μ s)] [T2Space X] [OpensMeasurableSpace X] {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 ≤ ε)
    (tail : ∀ s, (μ s).real Kᶜ ≤ ε) (n : ℕ) (s : S) :
    (μ s).real (T.cover K n s)ᶜ ≤ P.live H n s + ε := by
  induction n generalizing s with
  | zero =>
    simp only [cover, Chain.live]
    split
    · exact measureReal_le_one.trans (le_add_of_nonneg_right hε)
    · simpa only [zero_add] using tail s
  | succ n ih =>
    have m := (T.compact hK (n+1) s).measurableSet.compl
    simp only [cover, Chain.live] at m ⊢
    split
    next hs =>
      rw [if_pos hs] at m
      rw [T.push s _ m]
      calc
        _ ≤ P.step (fun t => P.live H n t + ε) s := by
          apply sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (P.nonneg s i)
          refine le_trans (measureReal_mono ?_) (ih _)
          intro x hx hy
          exact hx (Set.mem_iUnion.mpr ⟨i,x,hy,rfl⟩)
        _ = _ := by rw [P.step_add, P.step_const]
    next => simpa only [zero_add] using tail s

end Images
end FlagRecovery.Barrier
