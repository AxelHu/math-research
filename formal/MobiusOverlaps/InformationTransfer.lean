import MobiusOverlaps.ManyCuts
import MobiusOverlaps.Observation
import MobiusOverlaps.RateComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! One observation may contain every test simultaneously. Only
the exponential bound on U is required. The cardinality of R can
grow arbitrarily, and Y can be a general measurable space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
namespace MobiusOverlaps.Cuts

variable {X : Type*} [MeasurableSpace X] {P Q : ℕ → Measure X}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
  {U V R Y : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, Nonempty (U n)]
  [∀ n, Fintype (V n)] [∀ n, Fintype (R n)] [∀ n, MeasurableSpace (Y n)]

theorem Uniformly.finite_information (h : Uniformly P Q)
    (f : ∀ n, Readout X (Atom (U n) (V n) (R n))) {M : ℝ}
    (hm : 0 ≤ M) (size : ∀ᶠ n in atTop, log (Table.width (U n)) ≤ M*n)
    (hp : Negligible (fun n => (f n).information (P n))) :
    Negligible (fun n => (f n).information (Q n)) := by
  refine comparison_limit hm size (fun n => ((f n).table (Q n)).cmi_nonneg) ?_ hp
  intro η hη
  obtain ⟨C,hC,e⟩ := h _ hη
  exact ⟨C,fun n => (f n).comparison hC hη.le (e n)⟩

theorem Uniformly.observation_information (h : Uniformly P Q)
    (u : ∀ n, Readout X (U n)) (z : ∀ n, Observation X (Y n)) (r : ∀ n, Readout X (R n))
    {M : ℝ} (hm : 0 ≤ M) (size : ∀ᶠ n in atTop, log (Table.width (U n)) ≤ M*n)
    (hp : Negligible (fun n => (z n).cmi (u n) (r n) (P n))) :
    Negligible (fun n => (z n).cmi (u n) (r n) (Q n)) := by
  refine comparison_limit hm size (fun n => (z n).nonneg _ _ _) ?_ hp
  intro η hη
  obtain ⟨C,hC,e⟩ := h _ hη
  exact ⟨C,fun n => (z n).compare (u n) (r n) hC hη.le (e n)⟩

attribute [local instance] markov_probability

theorem Process.cut_information {A : Type*} [MeasurableSpace A] (p : Process A)
    (b : ℕ → ℕ → ℤ) (k : ℕ) (κ : ℕ → Kernel (Path A) X) [∀ n, IsMarkovKernel (κ n)]
    (u : ∀ n, Readout X (U n)) (z : ∀ n, Observation X (Y n)) (r : ∀ n, Readout X (R n))
    {C : ℝ} (hc : 0 ≤ C)
    (size : ∀ᶠ n in atTop, (Fintype.card (U n) : ℝ) ≤ (2:ℝ)^(C*n))
    (hp : Negligible (fun n => (z n).cmi (u n) (r n) (p.law.bind (κ n)))) :
    Negligible (fun n => (z n).cmi (u n) (r n) ((p.reference (b n) k).bind (κ n))) := by
  refine (p.observed_cuts b k κ).observation_information u z r
    (mul_nonneg hc (log_nonneg (by norm_num : (1:ℝ) ≤ 2))) ?_ hp
  filter_upwards [size] with n hn
  refine (log_le_log (Table.width_pos (U n)) hn).trans_eq ?_
  rw [log_rpow (by norm_num)]
  ring

end MobiusOverlaps.Cuts
