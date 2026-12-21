import CutOverlaps.QuotientRaster

/-! A bounded scalar carries at most one bit of information
per scale, plus an absolute endpoint cost. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Cells Finset
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (mg : MeasurableSet G)


theorem scalar_size (k : ℕ) {M z : ℝ} (pm : 0 < M) (bound : |z| ≤ M) :
    digit k 0 (z/M) ∈ Icc (-((2:ℤ)^k)) ((2:ℤ)^k) := by
  have h : |z/M| ≤ 1 := by
    rw [abs_div,abs_of_pos pm]
    exact (div_le_one pm).mpr bound
  have v : |z/M/period k| ≤ (2:ℝ)^k := by
    rw [abs_div,abs_of_pos (period_pos k),div_le_iff₀ (period_pos k),
      TestGeometry.cancel_period]
    exact h
  rw [mem_Icc,digit,add_zero]
  have a : ((-((2:ℤ)^k):ℤ):ℝ) ≤ z/M/period k := by
    push_cast
    exact (abs_le.mp v).1
  have b : z/M/period k ≤ (((2:ℤ)^k:ℤ):ℝ) := by
    push_cast
    exact (abs_le.mp v).2
  exact ⟨Int.le_floor.mpr a,(Int.floor_mono b).trans_eq (Int.floor_intCast _)⟩

include mg in
theorem scalar_cost (R : Raster Ω Unit) (k : ℕ) {M : ℝ} (pm : 0 < M)
    (small : ∀ x, |R.value x ()| ≤ M) :
    cost μ G (R.cells k M univ) ≤ μ.real G * k + 3 / Real.log 2 := by
  apply cost_upper μ mg
  let T := Icc (-((2:ℤ)^k)) ((2:ℤ)^k)
  let X := R.cells k M univ
  let S (v : ℤ) := {x | digit k 0 (R.value x ()/M) = v}
  have inc : active G X ⊆ T.image S := by
    intro U hu
    obtain ⟨inP,_,_,_⟩ := mem_filter.mp hu
    obtain ⟨x,rfl⟩ := X.represented inP
    refine mem_image.mpr ⟨_,scalar_size k pm (small x),?_⟩
    ext y
    change _ ↔ y ∈ (R.cells k M univ).atPoint x
    rw [R.same]
    exact ⟨fun h i _ => by cases i; exact h,fun h => h () (mem_univ _)⟩
  have size : T.card ≤ 3*2^k := by
    unfold T
    rw [Int.card_Icc]
    have h : (0:ℤ) < 2^k := by positivity
    have : ((3*2^k:ℕ):ℤ) = 3 * 2^k := by push_cast; rfl
    omega
  have count : ((active G X).card:ℝ) ≤ 3*(2:ℝ)^k := by
    exact_mod_cast (card_le_card inc).trans (card_image_le.trans size)
  refine (mul_le_mul_of_nonneg_right count (tolerance_pos k).le).trans_eq ?_
  change 3*(2:ℝ)^k*period k = 3
  rw [mul_assoc,TestGeometry.cancel_period,mul_one]

theorem extent_bound {K : Type*} [Fintype K] {x y : Space K}
    {r : ℝ} (nn : 0 ≤ r) (near : ∀ i, |x i - y i| ≤ r) :
    dist x y ≤ extent K * r := by
  rw [EuclideanSpace.dist_eq]
  have h : ∑ i, dist (x i) (y i)^2 ≤ ∑ _ : K, r^2 := by
    refine sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ _
    rw [Real.dist_eq]
    exact near i
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Real.sqrt_mul (by positivity),Real.sqrt_sq nn,extent]

end CutOverlaps.Dictionary.Past.Quotient
