import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Real

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Address

open MeasureTheory

variable {I : Type*} [MeasurableSpace I]

def prepend (i : I) (ω : ℕ → I) : ℕ → I
  | 0 => i
  | n+1 => ω n

theorem measurable_prepend :
    Measurable (fun a : I × (ℕ → I) => prepend a.1 a.2) := by
  apply measurable_pi_iff.mpr
  rintro (_|n)
  · exact measurable_fst
  · exact (measurable_pi_apply n).comp measurable_snd

abbrev iid (p : Measure I) := Measure.infinitePi (fun _ : ℕ => p)

def before (s : Finset ℕ) :=
  (s.erase 0).preimage Nat.succ Nat.succ_injective.injOn

theorem mem_before {s : Finset ℕ} {n : ℕ} : n ∈ before s ↔ n+1 ∈ s := by
  rw [before, mem_preimage, mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨Nat.succ_ne_zero n,h⟩⟩

omit [MeasurableSpace I] in
theorem pre_box (s : Finset ℕ) (t : ℕ → Set I) :
    (fun a : I × (ℕ → I) => prepend a.1 a.2) ⁻¹' ((s : Set ℕ).pi t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        ((before s : Set ℕ).pi (fun i => t (i+1))) := by
  ext a
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, mem_coe, mem_before]
  constructor
  · intro h
    constructor
    · split
      · exact h 0 ‹_›
      · exact Set.mem_univ _
    · exact fun i hi => h (i+1) hi
  rintro ⟨h0,h⟩ (_|i) hi
  · rw [if_pos hi] at h0
    exact h0
  · exact h i hi

/-- The product law really is unchanged by prepending an independent letter. -/
theorem iid_prepend (p : Measure I) [IsProbabilityMeasure p] :
    (p.prod (iid p)).map (fun a : I × (ℕ → I) => prepend a.1 a.2) = iid p := by
  refine Measure.eq_infinitePi _ fun s t h => ?_
  rw [Measure.map_apply measurable_prepend
    (MeasurableSet.pi s.countable_toSet (fun i _ => h i)), pre_box, Measure.prod_prod]
  unfold iid
  rw [Measure.infinitePi_pi _ (fun i _ => h (i+1))]
  have prod : ∏ i ∈ before s, p (t (i+1)) = ∏ i ∈ s.erase 0, p (t i) := by
    refine prod_preimage Nat.succ (s.erase 0) Nat.succ_injective.injOn
      (fun i => p (t i)) ?_
    rintro (_|i) hi hn
    · exact False.elim ((mem_erase.mp hi).1 rfl)
    · exact False.elim (hn ⟨i,rfl⟩)
  rw [prod]
  split
  next h0 => exact mul_prod_erase s (fun i => p (t i)) h0
  next h0 => rw [measure_univ, one_mul, erase_eq_of_notMem h0]

end Address
end FlagRecovery.Barrier
