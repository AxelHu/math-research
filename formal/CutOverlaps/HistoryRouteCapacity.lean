import CutOverlaps.HistoryRoutePrice

/-! A predecessor carries the mass of all initial records that can
reach it. Disjoint sets of initial records give a conditional code. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Route
open Cells

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} {Y P : Cells Ω}

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (η : Measure X) [IsFiniteMeasure η] {u v : Ω → Set X}

theorem capacity (mb : MeasurableSet B)
    (h₁ : Integrable (fun x => bits (η.real (u x))) μ)
    (h₂ : Integrable (fun x => bits (η.real (v x))) μ)
    (pos : ∀ x ∈ B, 0 < η.real (u x))
    (step : ∀ x ∈ B, ∀ y ∈ B, y ∈ P.atPoint x → u y ⊆ v x)
    (split : ∀ x ∈ B, ∀ y ∈ B, y ∈ P.atPoint x → (u x ∩ u y).Nonempty →
      y ∈ Y.atPoint x) :
    entropy μ B Y P ≤ (∫ x in B, bits (η.real (u x)) ∂μ) -
      ∫ x in B, bits (η.real (v x)) ∂μ := by
  rw [←integral_sub h₁.integrableOn h₂.integrableOn]
  refine invoice mb (h₁.sub h₂) ?_
  intro U hU
  let reach (V : Set Ω) := {a | ∃ x ∈ (B ∩ U) ∩ V, a ∈ u x}
  have same {x y : Ω} (hx : x ∈ U) (hy : y ∈ U) : y ∈ P.atPoint x := by
    rw [P.eq_of_mem hU hx]
    exact hy
  have dis : PairwiseDisjoint (↑Y.parts : Set (Set Ω)) reach := by
    intro V hV W hW ne
    apply Set.disjoint_left.mpr
    rintro a ⟨x,hx,hax⟩ ⟨y,hy,hay⟩
    have eq := split x hx.1.1 y hy.1.1 (same hx.1.2 hy.1.2) ⟨a,hax,hay⟩
    rw [Y.eq_of_mem hV hx.2] at eq
    exact ne ((Y.eq_of_mem hV eq).symm.trans (Y.eq_of_mem hW hy.2))
  let m (V : Set Ω) := η.real (reach V)
  let D := ∑ V ∈ Y.parts, m V
  have nn (V : Set Ω) (_ : V ∈ Y.parts) : 0 ≤ m V := measureReal_nonneg
  have nd : 0 ≤ D := Finset.sum_nonneg nn
  refine ⟨fun V => m V / D,fun V hV => div_nonneg (nn V hV) nd,?_,?_⟩
  · rw [←Finset.sum_div]
    exact div_self_le_one _
  intro V hV x hx
  have lo : η.real (u x) ≤ m V :=
    measureReal_mono fun a ha => ⟨x,hx,ha⟩
  have pm := (pos x hx.1.1).trans_le lo
  have pd : 0 < D := pm.trans_le (Finset.single_le_sum nn hV)
  have hi : D ≤ η.real (v x) := by
    unfold D m
    rw [←measureReal_biUnion_finset dis (fun V _ => (Set.to_countable _).measurableSet)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro a ha
    obtain ⟨_,_,y,hy,hay⟩ := mem_iUnion₂.mp ha
    exact step x hx.1.1 y hy.1.1 (same hx.1.2 hy.1.2) hay
  refine ⟨div_pos pm pd,?_⟩
  change bits (m V / D) ≤ bits (η.real (u x)) - bits (η.real (v x))
  unfold bits
  rw [Real.log_div pm.ne' pd.ne',←sub_div]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  linarith only [Real.log_le_log (pos x hx.1.1) lo, Real.log_le_log pd hi]

end CutOverlaps.History.Route
