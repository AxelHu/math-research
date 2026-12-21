import CutOverlaps.Envelope

/-! The two endpoint averages are taken from common positions
after recentering each target. Reversing the target order at the
right end removes dependence on the total number of targets. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*}

def spanLength (n s k : ℕ) := n+(k-1)*s

def common (n s : ℕ) (U V : Set (Path A)) (a : ℝ) (x : Path A) :=
  envelope (shift (-(s:ℤ))) U a x +
    envelope (shift (s:ℤ)) (shift n ⁻¹' V) a x

theorem common_nonneg (n s : ℕ) (U V : Set (Path A)) {a : ℝ} (ha : 0 ≤ a)
    (x : Path A) : 0 ≤ common n s U V a x :=
  add_nonneg (envelope_nonneg _ _ ha _) (envelope_nonneg _ _ ha _)

theorem shift_twice (j k : ℤ) (x : Path A) :
    shift k (shift j x) = shift (j+k) x := by
  funext i
  simp only [shift]
  congr 1
  ring

theorem center_right (n s k i : ℕ) (hi : i < k) (x : Path A) :
    shift (spanLength n s k) (shift (-((i:ℤ)*s)) x) =
      shift n (shift (((k-1-i : ℕ):ℤ)*s) x) := by
  rw [shift_twice,shift_twice]
  congr 1
  rw [spanLength,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ k-1)]
  ring

theorem end_indicators {D U V : Set (Path A)} {n s k : ℕ}
    (cover : D ⊆ U ∪ (shift (spanLength n s k) ⁻¹' V)) (x : Path A) :
    (∑ i ∈ Finset.range k, bit D (shift (-((i:ℤ)*s)) x)) ≤
      (∑ i ∈ Finset.range k, bit U (shift ((i:ℤ)*(-(s:ℤ))) x)) +
      (∑ i ∈ Finset.range k, bit (shift n ⁻¹' V) (shift ((i:ℤ)*s) x)) := by
  rw [←Finset.sum_range_reflect (fun i : ℕ => bit (shift n ⁻¹' V)
    (shift ((i:ℤ)*s) x)) k,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_neg,bit_preimage,←center_right n s k i (Finset.mem_range.mp hi)]
  let y := shift (-((i:ℤ)*s)) x
  change bit D y ≤ bit U y + bit V (shift (spanLength n s k) y)
  by_cases h : y ∈ D
  · rcases cover h with e | e
    · rw [show bit U y = 1 from indicator_of_mem e _]
      exact (bit_le_one _ _).trans (le_add_of_nonneg_right (bit_nonneg _ _))
    · change shift (spanLength n s k) y ∈ V at e
      rw [show bit V (shift (spanLength n s k) y) = 1 from indicator_of_mem e _]
      exact (bit_le_one _ _).trans (le_add_of_nonneg_left (bit_nonneg _ _))
  · rw [show bit D y = 0 from indicator_of_notMem h _]
    exact add_nonneg (bit_nonneg _ _) (bit_nonneg _ _)

theorem common_bound {D U V : Set (Path A)} {n s k : ℕ}
    (cover : D ⊆ U ∪ (shift (spanLength n s k) ⁻¹' V))
    {a : ℝ} (ha : 0 < a) (x : Path A) :
    (∑ i ∈ Finset.range k, bit D (shift (-((i:ℤ)*s)) x)) ≤
      (k:ℝ) * common n s U V a x := by
  rw [common,mul_add]
  exact (end_indicators cover x).trans (add_le_add (shifted_sum _ _ ha k x)
    (shifted_sum _ _ ha k x))

variable [MeasurableSpace A] (p : Process A) {U V : Set (Path A)}

theorem common_integrable (n s : ℕ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (a : ℝ) : Integrable (common n s U V a) p.law :=
  (envelope_integrable p.law (measurable_shift _) hU a).add
    (envelope_integrable p.law (measurable_shift _) (hV.preimage (measurable_shift _)) a)

theorem common_mean (n s : ℕ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    {a : ℝ} (ha : 0 < a) (u : p.law.real U ≤ a^2) (v : p.law.real V ≤ a^2) :
    (∫ x, common n s U V a x ∂p.law) ≤ 4*a := by
  have v' : p.law.real (shift n ⁻¹' V) ≤ a^2 := by rw [p.shift_measure hV]; exact v
  unfold common
  rw [integral_add (envelope_integrable p.law (measurable_shift _) hU a)
    (envelope_integrable p.law (measurable_shift _) (hV.preimage (measurable_shift _)) a)]
  have b := envelope_mean (shift_preserving p (-(s:ℤ))) hU ha u
  have c := envelope_mean (shift_preserving p s) (hV.preimage (measurable_shift _)) ha v'
  linarith only [b,c]

end CutOverlaps
