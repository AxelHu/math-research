import MultiplicativeConvolutions.OriginalGridEntropy
import MultiplicativeConvolutions.ShiftAveragedEntropyContinuity

/-! The finitely represented original entropy is exactly Shannon entropy
of the unbounded integer grid; clipping is not a changed definition of
the lower entropy dimension. -/
noncomputable section
namespace MultiplicativeConvolutions.IntegerGridMarginal
open MeasureTheory Set Filter
open MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open scoped Classical
def integerEntropy (ν : Measure ℝ) (t : ℝ) := ∑' z : ℤ,entropyTerm ((ν {x | ⌊Real.exp t*x⌋=z}).toReal)
def lowerDimension (ν : Measure ℝ) := liminf (fun t : ℝ=>integerEntropy ν t/t) atTop

theorem true_marginal_grid (ν : Measure ℝ) (B : ℕ) (hB : ∀ᵐ (x : ℝ) ∂ν,|x|≤(B:ℝ)) (t : ℝ) :
    integerEntropy ν t=marginalEntropy ν B t := by
  let K := radius B t
  let f (x : ℝ) : ℤ := ⌊Real.exp t*x⌋
  let S := Finset.Icc (-(K:ℤ)) (K:ℤ)
  have hx : ∀ᵐ x ∂ν,(scalarGrid B t x).val=f x := by
    filter_upwards [hB] with x hx
    apply clipCoordinate_of_mem
    have hz : |Real.exp t*x|≤(K:ℝ) := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp t*(B:ℝ) := mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
        _ ≤ 2*Real.exp t*(B:ℝ) := by nlinarith only [mul_nonneg (Real.exp_pos t).le (Nat.cast_nonneg (α:=ℝ) B)]
        _ ≤ _ := radius_bound B t
    exact ⟨Int.le_floor.mpr (by exact_mod_cast (abs_le.mp hz).1),
      (Int.floor_le_floor (show Real.exp t*x≤((K:ℤ):ℝ) by exact_mod_cast (abs_le.mp hz).2)).trans_eq (by simp [K])⟩
  let mass (z : ℤ) := (ν {x | f x=z}).toReal
  have hmass (z : GridCoordinate K) : mass z.val=obsWeight ν (scalarGrid B t) z := by
    unfold mass obsWeight
    congr 1
    apply measure_congr
    filter_upwards [hx] with x he
    apply propext
    change (f x=z.val) ↔ scalarGrid B t x=z
    rw [←he];exact Subtype.ext_iff.symm
  have hout (z : ℤ) (hz : z∉S) : entropyTerm (mass z)=0 := by
    have hzero : ν {x | f x=z}=0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hx] with x he
      intro h
      have hz' : (scalarGrid B t x).val∈S := (scalarGrid B t x).property
      exact hz (show z∈S by rwa [he,show f x=z from h] at hz')
    simp [mass,hzero,entropyTerm]
  change (∑' z : ℤ,entropyTerm (mass z))=∑ z : GridCoordinate K,entropyTerm (obsWeight ν (scalarGrid B t) z)
  rw [tsum_eq_sum hout]
  calc
    _ = ∑ z : GridCoordinate K,entropyTerm (mass z.val) := (Finset.sum_attach S _).symm
    _ = _ := Finset.sum_congr rfl (fun z _=>congrArg entropyTerm (hmass z))

theorem dimension_eventual_bound (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℕ)
    (hB : ∀ᵐ (x : ℝ) ∂ν,|x|≤(B:ℝ)) {u : ℝ} (hu : u<lowerDimension ν) :
    ∀ᶠ t : ℝ in atTop,u<marginalEntropy ν B t/t := by
  have he (t : ℝ) := true_marginal_grid ν B hB t
  have hl : atTop.IsBoundedUnder (· ≥ ·) (fun t : ℝ=>integerEntropy ν t/t) := by
    apply isBoundedUnder_of_eventually_ge (a:=0)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [he];exact div_nonneg (obsEntropy_nonnegative ν _) ht.le
  exact (eventually_lt_of_lt_liminf hu hl).mono (fun t ht=>by rwa [he] at ht)
end MultiplicativeConvolutions.IntegerGridMarginal
