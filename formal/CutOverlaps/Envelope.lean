import CutOverlaps.Peak
import MobiusOverlaps.Window

/-! A single integrable envelope for every averaging length.
Its mean is at most twice the square root of the exceptional mass.
The normalization uses real division and includes length zero. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {S : Set X} {a : ℝ}

def envelope (T : X → X) (S : Set X) (a : ℝ) (x : X) :=
  a + bit (exceptionalAverage T (bit S) a) x

omit [MeasurableSpace X] in
theorem envelope_nonneg (T : X → X) (S : Set X) (ha : 0 ≤ a) (x : X) :
    0 ≤ envelope T S a x := add_nonneg ha (bit_nonneg _ _)

theorem envelope_integrable (μ : Measure X) [IsProbabilityMeasure μ]
    (hT : Measurable T) (hS : MeasurableSet S) (a : ℝ) :
    Integrable (envelope T S a) μ :=
  (integrable_const a).add (bit_integrable μ
    (average_measurable hT (bit_measurable hS) a))

theorem envelope_mean (hT : MeasurePreserving T μ μ)
    (hS : MeasurableSet S) (ha : 0 < a) (h : μ.real S ≤ a^2) :
    (∫ x, envelope T S a x ∂μ) ≤ 2*a := by
  have hm := average_measurable hT.measurable (bit_measurable hS) a
  have m := maximal_cover hT (bit_measurable hS) (bit_integrable μ hS)
    (bit_nonneg S) ha
  rw [bit_mean μ hS] at m
  have u : μ.real S / a ≤ a := (div_le_iff₀ ha).mpr (by simpa [sq] using h)
  unfold envelope
  rw [integral_add (integrable_const a) (bit_integrable μ hm),
    integral_const,probReal_univ,one_smul,bit_mean μ hm]
  linarith only [m,u]

omit [MeasurableSpace X] in
theorem sum_envelope (T : X → X) (S : Set X) (ha : 0 < a) (k : ℕ) (x : X) :
    (∑ i ∈ Finset.range k, bit S (T^[i] x)) ≤ (k:ℝ) * envelope T S a x := by
  by_cases h : x ∈ exceptionalAverage T (bit S) a
  · have e : envelope T S a x = a+1 := by
      unfold envelope
      rw [show bit (exceptionalAverage T (bit S) a) x = 1 from indicator_of_mem h _]
    rw [e]
    calc
      _ ≤ ∑ _ ∈ Finset.range k, (1:ℝ) :=
        Finset.sum_le_sum fun _ _ => bit_le_one _ _
      _ = (k:ℝ) * 1 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha.le) (by positivity)
  · have e : envelope T S a x = a := by
      unfold envelope
      rw [show bit (exceptionalAverage T (bit S) a) x = 0 from indicator_of_notMem h _,add_zero]
    rw [e]
    by_contra! gt
    have p := (sub_pos.mpr gt).trans_le (sum_le_peak T (bit S) a k x)
    cases k with
    | zero => exact lt_irrefl _ p
    | succ n => exact h (mem_iUnion.mpr ⟨n,p⟩)

variable {A : Type*} [MeasurableSpace A]

theorem shift_preserving (p : Process A) (s : ℤ) :
    MeasurePreserving (shift s) p.law p.law := ⟨measurable_shift s,p.stationary s⟩

omit [MeasurableSpace A] in
theorem iterate_shift (s : ℤ) (i : ℕ) (x : Path A) :
    (shift s)^[i] x = shift ((i:ℤ)*s) x := by
  induction i generalizing x with
  | zero =>
    funext j
    simp [shift]
  | succ i ih =>
    rw [Function.iterate_succ_apply,ih]
    funext j
    simp only [shift,Nat.cast_succ]
    congr 1
    ring

omit [MeasurableSpace A] in
theorem shifted_sum (s : ℤ) (U : Set (Path A)) (ha : 0 < a) (k : ℕ) (x : Path A) :
    (∑ i ∈ Finset.range k, bit U (shift ((i:ℤ)*s) x)) ≤
      (k:ℝ) * envelope (shift s) U a x := by
  simpa only [iterate_shift] using sum_envelope (shift s) U ha k x

end CutOverlaps
