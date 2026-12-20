import ExposureLength.LengthBound
import ExposureLength.FailureCost

/-! Exact first failure of domination, including empty index types.
The last two equivalences use the fixed order and the whole model
class respectively. -/

noncomputable section
namespace TangentChains.Length

open Reduction Depth
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {m : ℕ}

theorem failure_iff_defect (hc : ConeHyp K) :
    ¬DominationFor K (Fin m) ↔ Defect K m := by
  refine ⟨?_,missing_implies_failure hc⟩
  intro hd
  unfold DominationFor at hd
  push Not at hd
  obtain ⟨F,R,hm,hr,h,hh,hu⟩ := hd
  simpa only [Fintype.card_fin] using defect_of_ratio hc hm hr hh hu

theorem length_criterion (hc : ConeHyp K) :
    DominationFor K (Fin m) ↔ ¬Defect K m :=
  not_iff_not.mp (by rw [not_not,failure_iff_defect hc])

theorem first_length (hc : ConeHyp K) :
    (¬DominationFor K (Fin m) ∧ ∀ n < m, DominationFor K (Fin n)) ↔
      Defect K m ∧ ∀ n < m, ¬Defect K n := by
  simp only [length_criterion hc,not_not]

theorem thin_iff_no_defect (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) :
    ThinMargins K (Fin m) ↔ ¬Defect K m :=
  (domination_iff_thin hc hk).symm.trans (length_criterion hc)

theorem margins_iff_no_defect (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) :
    AllMargins K (Fin m) ↔ ¬Defect K m :=
  (domination_iff_all hc hk).symm.trans (length_criterion hc)

end TangentChains.Length
