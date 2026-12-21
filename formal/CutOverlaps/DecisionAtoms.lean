import CutOverlaps.SampleTests
import CutOverlaps.SplitInformation

/-! A test bound holding on every retained atom also holds on
every union of such atoms. The union may be chosen using the
retained probabilities. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Decision

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Cells Ω} {D A T X Y : Set Ω} {u v : ℝ}

def Stable (P : Cells Ω) (D : Set Ω) := ∀ x ∈ D, P.atPoint x ⊆ D

theorem Stable.left (d : Stable P D) {mA : MeasurableSet A}
    (h : P.refines (Cells.flag A mA)) : Stable P (D ∩ A) := by
  classical
  intro x hx y hy
  exact ⟨d x hx.1 hy,by simpa only [Cells.flag,hx.2,if_true] using h x hy⟩

theorem Stable.right (d : Stable P D) {mA : MeasurableSet A}
    (h : P.refines (Cells.flag A mA)) : Stable P (D ∩ Aᶜ) := by
  classical
  intro x hx y hy
  have n : x ∉ A := hx.2
  exact ⟨d x hx.1 hy,by simpa only [Cells.flag,n,if_false] using h x hy⟩

theorem Stable.aggregate [IsFiniteMeasure μ]
    (d : Stable P D) (mD : MeasurableSet D) (mX : MeasurableSet X) (mY : MeasurableSet Y)
    (supported : ∀ᵐ x ∂μ, x ∈ T)
    (test : ∀ x ∈ D, x ∈ T → u * μ.real (X ∩ P.atPoint x) ≤ v * μ.real (Y ∩ P.atPoint x)) :
    u * μ.real (X ∩ D) ≤ v * μ.real (Y ∩ D) := by
  rw [←P.mass_sum μ (mX.inter mD),←P.mass_sum μ (mY.inter mD),
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  rw [inter_assoc,inter_assoc]
  rcases ((D ∩ U) ∩ T).eq_empty_or_nonempty with z|⟨x,hx⟩
  · have n (B : Set Ω) : μ.real (B ∩ (D ∩ U)) = 0 := by
      have sub : B ∩ (D ∩ U) ⊆ Tᶜ := by
        intro y hy h
        exact (show y ∈ (∅ : Set Ω) from z ▸ (show y ∈ D ∩ U ∩ T from ⟨hy.2,h⟩)).elim
      have t : μ Tᶜ = 0 := ae_iff.mp supported
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (measure_mono_null sub t)
    rw [n,n,mul_zero,mul_zero]
  rw [←P.eq_of_mem hU hx.1.2,inter_eq_right.mpr (d x hx.1.1)]
  exact test x hx.1.1 hx.2

end CutOverlaps.Decision
