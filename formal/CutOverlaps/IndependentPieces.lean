import CutOverlaps.MeasureComparison
import CutOverlaps.Normalized

/-! Two readings that are independent under a reference
experiment carry only bounded information under any law with a
uniformly bounded density relative to that experiment. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω]

def Separate (μ : Measure Ω) (X Y : Cells Ω) : Prop :=
  ∀ x, μ.real (Y.atPoint x ∩ X.atPoint x) = μ.real (Y.atPoint x) * μ.real (X.atPoint x)

variable {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsFiniteMeasure ν] {X Y : Cells Ω}

theorem Separate.zero (h : Separate μ X Y) : cmi μ X Y (blank Ω) = 0 := by
  rw [cmi,pair_unit,sub_eq_zero,entropy,entropy,setIntegral_univ,setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [positive_cells μ X univ,positive_cells μ Y univ] with x hx hy
  specialize hx (mem_univ x)
  specialize hy (mem_univ x)
  rw [univ_inter] at hx hy
  simp only [score,pointCost,pair,blank_at,univ_inter,probReal_univ,h x,bits,
    Real.log_one,Real.log_mul hy hx]
  ring

theorem Separate.bounded (h : Separate μ X Y) {C : ℝ} (hc : 0 ≤ C)
    (bound : Dominates μ ν C) : cmi ν X Y (blank Ω) ≤ C / Real.log 2 := by
  have b := cmi_comparison hc bound X Y (blank Ω)
  rw [h.zero,zero_add,←mul_div_assoc,mul_one] at b
  exact b

end CutOverlaps.Cells
