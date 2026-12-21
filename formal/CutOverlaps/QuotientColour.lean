import CutOverlaps.QuotientDeletion

/-! A finite colour distinguishes nearby cells. Representatives
of distinct cells in the same colour have disjoint witnesses of
mass at least the stated threshold. No measurable choice of
representatives is required. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Cells Finset
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (mg : MeasurableSet G)

variable {C : Type*} [Fintype C]
theorem capacity (P : Cells Ω) (colour : Ω → C) (W : Ω → Set Ω) (t : ℝ)
    (meas : ∀ x, MeasurableSet (W x))
    (mass : ∀ x ∈ G, tolerance t ≤ μ.real (W x))
    (separates : ∀ x y, colour x = colour y →
      (W x ∩ W y).Nonempty → y ∈ P.atPoint x) :
    (active G P).card * tolerance t ≤ Fintype.card C := by
  rcases G.eq_empty_or_nonempty with z|live
  · simp [active,z]
  let T := active G P
  let x (U : Set Ω) := if h : (G ∩ U).Nonempty then h.choose else live.choose
  have rep (U) (h : U ∈ T) : x U ∈ G ∩ U := by
    have f := (mem_filter.mp h).2
    unfold x
    rw [dif_pos f]
    exact f.choose_spec
  let f (U) := colour (x U)
  let E (U) := W (x U)
  have block (d : C) : ∑ U ∈ T.filter (fun V => f V = d), tolerance t ≤ 1 := by
    let S := T.filter fun V => f V = d
    have dis : Set.PairwiseDisjoint (↑S : Set (Set Ω)) E := by
      intro U hU V hV neq
      apply Set.disjoint_left.mpr
      intro z uz vz
      obtain ⟨a,ac⟩ := mem_filter.mp (show U ∈ S from hU)
      obtain ⟨b,bc⟩ := mem_filter.mp (show V ∈ S from hV)
      have e := separates (x U) (x V) (ac.trans bc.symm) ⟨z,uz,vz⟩
      have eq := P.eq_of_mem (mem_filter.mp a).1 (rep _ a).2
      have eq' := P.eq_of_mem (mem_filter.mp b).1 (rep _ b).2
      exact neq (eq.symm.trans ((P.stable e).symm.trans eq'))
    have h (U) (hu : U ∈ S) : tolerance t ≤ μ.real (E U) :=
      mass _ (rep _ (mem_filter.mp hu).1).1
    refine (sum_le_sum h).trans ?_
    rw [←measureReal_biUnion_finset dis (fun _ _ => meas _)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have maps : ∀ U ∈ T, f U ∈ (univ : Finset C) := fun _ _ => mem_univ _
  have h := sum_le_sum (s := univ) (fun d _ => block d)
  rw [sum_fiberwise_of_maps_to maps,sum_const,nsmul_eq_mul,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at h
  exact h

include mg in
theorem heavy_cost (P : Cells Ω) (colour : Ω → C) (W : Ω → Set Ω) (t : ℝ)
    (meas : ∀ x, MeasurableSet (W x))
    (mass : ∀ x ∈ G, tolerance t ≤ μ.real (W x))
    (separates : ∀ x y, colour x = colour y →
      (W x ∩ W y).Nonempty → y ∈ P.atPoint x) :
    cost μ G P ≤ μ.real G * t + Fintype.card C / Real.log 2 :=
  cost_upper μ mg P t _ (capacity μ P colour W t meas mass separates)

end CutOverlaps.Dictionary.Past.Quotient
