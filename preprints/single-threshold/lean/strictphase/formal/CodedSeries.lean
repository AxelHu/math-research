import IndependentLetter
import BarrierKernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Address

open MeasureTheory Filter Topology

variable {I E : Type*}

/-- Leftmost map first, applied to the truncation of the remaining letters. -/
def partialPoint [Zero E] (f : I → E → E) : ℕ → (ℕ → I) → E
  | 0 => fun _ => 0
  | n+1 => fun ω => f (ω 0) (partialPoint f n (fun i => ω (i+1)))

theorem measurable_partial [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Zero E] [MeasurableSpace E] {f : I → E → E} (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    Measurable (partialPoint f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let tail : (ℕ → I) → ℕ → I := fun ω i => ω (i+1)
    have ht : Measurable tail := measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1)
    intro L hL
    have split : partialPoint f (n+1) ⁻¹' L =
        ⋃ i : I, {ω : ℕ → I | ω 0 = i} ∩ tail ⁻¹' (partialPoint f n ⁻¹' (f i ⁻¹' L)) := by
      ext ω
      constructor
      · exact fun h => Set.mem_iUnion.mpr ⟨ω 0,rfl,h⟩
      · intro h
        obtain ⟨i,hi,hx⟩ := Set.mem_iUnion.mp h
        change ω 0 = i at hi
        subst i
        exact hx
    rw [split]
    apply MeasurableSet.iUnion
    intro i
    have atZero : Measurable (fun ω : ℕ → I => ω 0) := measurable_pi_apply _
    have zero : MeasurableSet {ω : ℕ → I | ω 0 = i} :=
      atZero (measurableSet_singleton i)
    exact zero.inter (ht (ih (hf i hL)))

variable [Fintype I] [NormedAddCommGroup E] {r : ℝ} {f : I → E → E}

def coded (f : I → E → E) (ω : ℕ → I) : E :=
  limUnder atTop (fun n => partialPoint f n ω)

theorem series_bound (hr : 0 ≤ r)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y) (n : ℕ) (ω : ℕ → I) :
    dist (partialPoint f n ω) (partialPoint f (n+1) ω) ≤
      (∑ i, dist 0 (f i 0)) * r^n := by
  induction n generalizing ω with
  | zero =>
    rw [pow_zero, mul_one]
    exact single_le_sum (f := fun i => dist 0 (f i 0))
      (fun _ _ => dist_nonneg) (mem_univ (ω 0))
  | succ n ih =>
    simp only [partialPoint]
    refine (lip _ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (ih (fun i => ω (i+1))) hr).trans_eq
      (by rw [pow_succ]; ring)

variable [CompleteSpace E]

theorem series_limit (hr : 0 ≤ r) (hu : r < 1)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y) (ω : ℕ → I) :
    Tendsto (fun n => partialPoint f n ω) atTop (𝓝 (coded f ω)) := by
  apply tendsto_nhds_limUnder
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r _ hu (fun n => series_bound hr lip n ω))

theorem coding_rule (hr : 0 ≤ r) (hu : r < 1)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y)
    (hf : ∀ i, Continuous (f i)) (i : I) (ω : ℕ → I) :
    coded f (prepend i ω) = f i (coded f ω) := by
  have h₁ := (series_limit hr hu lip (prepend i ω)).comp (tendsto_add_atTop_nat 1)
  have h₂ := ((hf i).tendsto _).comp (series_limit hr hu lip ω)
  exact tendsto_nhds_unique h₁ h₂

theorem measurable_coded [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace E] [BorelSpace E] (hr : 0 ≤ r) (hu : r < 1)
    (lip : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y)
    (hf : ∀ i, Continuous (f i)) : Measurable (coded f) :=
  measurable_of_tendsto_metrizable (measurable_partial fun i => (hf i).measurable)
    (tendsto_pi_nhds.mpr (series_limit hr hu lip))

end Address
end FlagRecovery.Barrier
