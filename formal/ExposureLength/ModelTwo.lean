import ExposureLength.TwoForms

/-! The exact implication for the model classes of #197 and #211.
A countable two-term test and a bounded-size test on the same
order suffice for a uniform margin in every model of a given length. -/

noncomputable section
namespace TangentChains.Depth

open Sections
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {m : ℕ}

theorem bounded_iff_closed (hc : ConeHyp K) (hb : BoundedSections K 2) :
    BoundedSections K m ↔ ClosedSections K m :=
  (domination_iff_bounded hc).symm.trans
    ((domination_iff_stable hc ((domination_iff_bounded hc).mpr hb)).trans (stable_iff_closed hc))

theorem universal_margin_iff [Fintype ι] (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)
    (hi : 2 ≤ Fintype.card ι) :
    AllMargins K ι ↔ ThinMargins K (Fin 2) ∧ OnOneOrder K ι :=
  (domination_iff_all hc hk).symm.trans ((two_form_criterion hc hi).trans
    (and_congr (domination_iff_thin hc hk) (stable_iff_one_order hc hk)))

theorem margins_iff_coverage [Finite ι] (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)
    (ht : ThinMargins K (Fin 2)) : AllMargins K ι ↔ AllCovered K ι :=
  (domination_iff_all hc hk).symm.trans
    ((domination_iff_stable hc ((domination_iff_thin hc hk).mpr ht)).trans
      (stable_iff_all hc hk))

theorem margins_iff_sizes [Finite ι] (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)
    (ht : ThinMargins K (Fin 2)) : AllMargins K ι ↔ AllBounded K ι :=
  (margins_iff_coverage hc hk ht).trans all_iff_sizes

theorem margins_iff_sections (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) :
    AllMargins K (Fin m) ↔ BoundedSections K m :=
  (domination_iff_all hc hk).symm.trans (domination_iff_bounded hc)

theorem coverage_iff_sections (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) :
    AllCovered K (Fin m) ↔ ClosedSections K m :=
  (stable_iff_all hc hk).symm.trans (stable_iff_closed hc)

end TangentChains.Depth
