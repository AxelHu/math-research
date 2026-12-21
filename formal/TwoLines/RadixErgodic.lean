import TwoLines.PointwiseAverage
import TwoLines.Law
import Mathlib.Dynamics.Ergodic.AddCircle

/-!
# Ergodicity of the half-open address shift

Reduction modulo one followed by selection of the representative
in [0,1) intertwines the circle endomorphism and the digit shift.
-/

namespace TwoLines

noncomputable section

open Set MeasureTheory Filter Topology

def representative (z : AddCircle (1:ℝ)) : ℝ :=
  (AddCircle.equivIco (1:ℝ) 0 z).val

theorem representative_mem (z : AddCircle (1:ℝ)) :
    representative z ∈ Ico (0:ℝ) 1 := by
  simpa only [zero_add, representative] using (AddCircle.equivIco (1:ℝ) 0 z).property

theorem representative_coe {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    representative (x : AddCircle (1:ℝ)) = x := by
  rw [representative, AddCircle.equivIco_coe_eq (a := 0) (p := (1:ℝ))
    (show x ∈ Ico 0 (0+(1:ℝ)) by simpa only [zero_add] using hx)]

theorem coe_representative (z : AddCircle (1:ℝ)) :
    (representative z : AddCircle (1:ℝ)) = z :=
  (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply z

theorem representative_preserves :
    MeasurePreserving representative volume lengthLaw := by
  have hm : Measurable representative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable
  have hc : MeasurePreserving (fun y : ℝ => (y : AddCircle (1:ℝ))) lengthLaw volume := by
    simpa only [zero_add, lengthLaw, restrict_Ico_eq_restrict_Icc,
      restrict_Ioc_eq_restrict_Icc] using AddCircle.measurePreserving_mk (1:ℝ) 0
  refine ⟨hm, ?_⟩
  rw [← hc.map_eq, Measure.map_map hm hc.measurable]
  have h : ∀ᵐ x ∂lengthLaw, x ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  exact (Measure.map_congr (h.mono fun _ hx => representative_coe hx)).trans Measure.map_id

theorem shift_semiconj (N : ℕ) [NeZero N] :
    Function.Semiconj representative (fun z => (2*N) • z) (shift N) := by
  intro z
  have he : ((shift N (representative z)) : AddCircle (1:ℝ)) = (2*N) • z := by
    have h₁ (k : ℕ) : ((k : ℝ) : AddCircle (1:ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨(k:ℤ), by simp⟩
    have h₂ : radix N * representative z = (2*N) • representative z := by
      simp [radix, nsmul_eq_mul]
    rw [shift, AddCircle.coe_sub, h₁, sub_zero, h₂,
      AddCircle.coe_nsmul, coe_representative]
  exact (congrArg representative he.symm).trans
    (representative_coe (shift_mem N (representative_mem z)))

theorem shift_ergodic (N : ℕ) [NeZero N] : Ergodic (shift N) lengthLaw := by
  have hN := NeZero.pos N
  exact representative_preserves.ergodic_of_ergodic_semiconj
    (AddCircle.ergodic_nsmul (show 1 < 2*N by omega)) (shift_measurable N) (shift_semiconj N)

end
end TwoLines
