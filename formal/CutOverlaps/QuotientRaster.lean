import CutOverlaps.QuotientColour

/-! Finite readings of arbitrary bounded coordinate functions.
The physical side length is M times the dyadic period. Keeping
this factor explicit makes one fixed colouring suffice. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic

open Cells Finset

structure Raster (Ω I : Type*) [MeasurableSpace Ω] where
  value : Ω → I → ℝ
  meas : ∀ i, Measurable (fun x => value x i)
  bound : ∃ D : ℝ, ∀ x i, |value x i| ≤ D

namespace Raster
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (R : Raster Ω I)

def address (k : ℕ) (M : ℝ) (S : Finset I) (x : Ω) (i : I) :=
  if i ∈ S then digit k 0 (R.value x i/M) else 0

omit [Fintype I] in
theorem valid (k : ℕ) (M : ℝ) (S : Finset I) : Measurable (R.address k M S) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i ∈ S
  · simp only [address,h,if_true,digit,add_zero]
    exact (((R.meas i).div_const _).div_const _).floor
  simp only [address,h,if_false]
  exact measurable_const

theorem finite (k : ℕ) (M : ℝ) (S : Finset I) :
    (Set.range (R.address k M S)).Finite := by
  obtain ⟨D,hD⟩ := R.bound
  let N := |D| / |M| / period k
  have nn : 0 ≤ N := by unfold N; exact div_nonneg (by positivity) (period_pos _).le
  refine (Fintype.piFinset (fun _ : I => Finset.Icc ⌊-N⌋ ⌊N⌋)).finite_toSet.subset ?_
  rintro _ ⟨x,rfl⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  by_cases h : i ∈ S
  · have b : |R.value x i / M / period k| ≤ N := by
      rw [abs_div,abs_div,abs_of_pos (period_pos k)]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right ((hD x i).trans (le_abs_self D)) (abs_nonneg _))
        (period_pos _).le
    simp only [address,h,if_true,digit,add_zero]
    exact ⟨Int.floor_mono (abs_le.mp b).1,Int.floor_mono (abs_le.mp b).2⟩
  simp only [address,h,if_false]
  simpa only [Int.floor_zero] using
    And.intro (Int.floor_mono (neg_nonpos.mpr nn)) (Int.floor_mono nn)

def cells (k : ℕ) (M : ℝ) (S : Finset I) :=
  byLabel (R.address k M S)
    (fun z => R.valid k M S (measurableSet_singleton z)) (R.finite k M S)

theorem same {k : ℕ} {M : ℝ} {S : Finset I} {x y : Ω} :
    y ∈ (R.cells k M S).atPoint x ↔ ∀ i ∈ S,
      digit k 0 (R.value y i / M) = digit k 0 (R.value x i / M) := by
  change R.address k M S y = R.address k M S x ↔ _
  constructor
  · intro e i hi
    simpa only [address,hi,if_true] using congrFun e i
  intro h
  funext i
  by_cases hi : i ∈ S
  · simpa only [address,hi,if_true] using h i hi
  simp only [address,hi,if_false]

theorem close {k : ℕ} {M : ℝ} (pos : 0 < M) {S : Finset I} {x y : Ω}
    (e : y ∈ (R.cells k M S).atPoint x) (i : I) (hi : i ∈ S) :
    |R.value y i - R.value x i| ≤ M * period k := by
  have q := Phase.close ((R.same.mp e) i hi)
  rw [←sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,mul_comm] at q
  exact q

def tag (k : ℕ) (M : ℝ) (x : Ω) := Layout.color (R.address k M univ x)

theorem packed {k : ℕ} {M : ℝ} (pos : 0 < M) {S : Finset I} {x y : Ω}
    (col : R.tag k M x = R.tag k M y)
    (near : ∀ i ∈ S, |R.value y i - R.value x i| ≤ M * period k) :
    y ∈ (R.cells k M S).atPoint x := by
  apply R.same.mpr
  intro i hi
  have h : |R.value y i/M - R.value x i/M| ≤ period k := by
    rw [←sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,mul_comm]
    exact near i hi
  have a := neighbor_le (θ := 0) h
  rw [abs_sub_comm] at h
  have b := neighbor_le (θ := 0) h
  have c := congrArg Fin.val (congrFun col i)
  simp only [tag,Layout.color,address,mem_univ,if_true] at c
  omega

end Raster

end CutOverlaps.Dictionary.Past.Quotient
