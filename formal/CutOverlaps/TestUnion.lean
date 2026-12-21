import CutOverlaps.Bands
import CutOverlaps.CellInfo

/-! Union of tests for individual proposals, with the same input
cell and the same observation for every test. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Decision
open Components

variable {Ω I M : Type*} [MeasurableSpace Ω] [Fintype I]
    [PseudoMetricSpace M] {O : Cells Ω} {B : Set Ω}

theorem flag_iff (mB : MeasurableSet B) :
    O.refines (Cells.flag B mB) ↔
      ∀ x y, y ∈ O.atPoint x → (x ∈ B ↔ y ∈ B) := by
  constructor
  · intro h x y hy
    have t := h x hy
    by_cases hx : x ∈ B
    · simpa [hx] using (show y ∈ B by simpa [Cells.flag,hx] using t)
    · simpa [hx] using (show y ∉ B by simpa [Cells.flag,hx] using t)
  intro h x y hy
  by_cases hx : x ∈ B
  · simpa [Cells.flag,hx] using (h x y hy).mp hx
  · simpa [Cells.flag,hx] using (mt (h x y hy).mpr hx)

theorem flag_union {E : I → Set Ω} (meas : ∀ i, MeasurableSet (E i))
    (read : ∀ i, O.refines (Cells.flag (E i) (meas i))) :
    O.refines (Cells.flag (⋃ i, E i) (MeasurableSet.iUnion meas)) := by
  apply (flag_iff _).mpr
  intro x y h
  simp only [mem_iUnion]
  exact exists_congr (fun i => (flag_iff _).mp (read i) x y h)

theorem union_price {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : I → Set Ω} {D : Set Ω} {γ : ℝ} (nn : 0 ≤ γ)
    (h : ∀ i, μ.real (E i ∩ D) ≤ (γ / Fintype.card I) * μ.real D) :
    μ.real ((⋃ i, E i) ∩ D) ≤ γ * μ.real D := by
  rw [iUnion_inter]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card I)).eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul]
    exact mul_nonneg nn measureReal_nonneg
  rw [mul_div_cancel₀ _ h.ne']

end CutOverlaps.Decision
