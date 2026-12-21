import CutOverlaps.SignalTrials

/-! Subadditivity of information for experiments repeated
conditionally on the spelling. No independence given the
coarser report is required. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal.Copies
open Cells

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X R : Cells Ω} [Fintype J] (q : Copies μ X J)

theorem independent_cost (O : J → Cells Ω) (R : Cells Ω) :
    entropy q.law univ (q.allRead O R) (base J X) =
      ∑ i, entropy q.law univ (one i (O i)) (base J X) := by
  have live (i : J) : ∀ᵐ z ∂q.law,
      0 < q.law.real (((base J X).pair (one i (O i))).atPoint z) ∧
      0 < chance q.law (one i (O i)) (base J X) z :=
    (Angles.live_ae _ _).and (live_chance _ _ _)
  simp only [entropy,setIntegral_univ]
  rw [←integral_finset_sum _ (fun i _ =>
    score_integrable q.law univ (one i (O i)) (base J X))]
  apply integral_congr_ae
  filter_upwards [Angles.live_ae q.law (base J X),
    Angles.live_ae q.law ((base J X).pair (q.allRead O R)),ae_all_iff.mpr live] with z pos all each
  rw [score_chance _ _ _ all,q.conditional_product O R z pos]
  have eq (i : J) := score_chance q.law (one i (O i)) (base J X) (each i).1
  simp only [eq,bits]
  rw [Real.log_prod (fun i _ => (each i).2.ne'),←Finset.sum_neg_distrib,Finset.sum_div]

theorem information (h : X.refines R) (O : J → Cells Ω) :
    cmi q.law (base J X) (q.allRead O R) (base J R) ≤
      ∑ i, cmi (q.site i) X (O i) R := by
  have ref : (base J X).refines (base J R) := read_refines measurable_fst h
  have eq : (base J R).pair (base J X) = base J X :=
    (Cells.pair_comm _ _).trans (absorbed ref)
  have same (i : J) : cmi (q.site i) X (O i) R =
      entropy q.law univ (one i (O i)) (base J R) -
      entropy q.law univ (one i (O i)) (base J X) := by
    rw [←q.single_info h i,cmi_symm,cmi,eq]
  simp only [same,Finset.sum_sub_distrib]
  rw [cmi_symm,cmi,eq,q.independent_cost]
  exact sub_le_sub (vector_price q.law (fun i => one i (O i)) (base J R)) le_rfl

end CutOverlaps.Signal.Copies
