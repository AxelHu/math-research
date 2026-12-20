import AtomicProfiles.Entry
import Mathlib.MeasureTheory.Measure.Support

/-! A finite number of active components yields finite support. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Finset

lemma mixture_finite {ν : ℕ → Measure Torus} {p : ℕ → ℝ} {N : ℕ}
    (hν : ∀ i, (ν i).support.Finite) (hp : ∀ i, N ≤ i → p i = 0) :
    (mixture ν p).support.Finite := by
  let s : Set Torus := insert 0 (⋃ i ∈ range N, (ν i).support)
  have hs : s.Finite := (Set.Finite.biUnion (range N).finite_toSet
    (fun i _ => hν i)).insert _
  apply hs.subset
  apply Measure.support_subset_of_isClosed hs.isClosed
  change ∀ᵐ x ∂Measure.sum (components ν p), x ∈ s
  apply Measure.ae_sum_iff.mpr
  intro i
  cases i with
  | zero =>
    rw [components]
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact Set.mem_insert _ _
  | succ i =>
    rw [components]
    by_cases hi : i < N
    · apply Measure.ae_smul_measure
      filter_upwards [(ν i).support_mem_ae] with x hx
      exact Set.mem_insert_of_mem _ (Set.mem_biUnion (mem_range.mpr hi) hx)
    · rw [hp i (by omega), ENNReal.ofReal_zero, zero_smul]
      simp

end AtomicProfiles
