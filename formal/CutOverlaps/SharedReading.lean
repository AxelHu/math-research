import CutOverlaps.TerminalEstimate

noncomputable section

/-! A common finite observation can be priced once
against all coordinates. Separate and joint spelling
entropies account exactly for their dependence. -/

open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary.Shared
open Cells

variable {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem chain (X Y D : Cells Ω) : entropy P univ (X.pair Y) D =
    entropy P univ X D + entropy P univ Y (D.pair X) := by
  unfold entropy
  rw [←integral_add (score_integrable P _ _ _).integrableOn
    (score_integrable P _ _ _).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [score,pair_assoc]
  ring

omit [IsProbabilityMeasure P] in
theorem known {X D : Cells Ω} (h : D.refines X) : entropy P univ X D = 0 := by
  simp only [entropy,score,absorbed h,sub_self,integral_zero]

theorem monotone {X Y : Cells Ω} (h : X.refines Y) (D : Cells Ω) :
    entropy P univ Y D ≤ entropy P univ X D := by
  have e := known P ((D.snd X).trans h)
  linarith only [balance P univ X D Y,e,
    entropy_nonneg P MeasurableSet.univ X (D.pair Y)]

theorem pair (X Y D : Cells Ω) : entropy P univ (X.pair Y) D ≤
    entropy P univ X D + entropy P univ Y D :=
  (chain P X Y D).trans_le (add_le_add le_rfl (entropy_mono P MeasurableSet.univ Y (D.fst X)))

theorem gather (X : I → Cells Ω) (S : Finset I) (D : Cells Ω) :
    ∃ Q : Cells Ω, (∀ i ∈ S, Q.refines (X i)) ∧
      entropy P univ Q D ≤ ∑ i ∈ S, entropy P univ (X i) D := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨D,by simp,?_⟩
    rw [known P (show D.refines D from fun _ => Set.Subset.rfl),Finset.sum_empty]
  | @insert i S hi ih =>
    obtain ⟨Q,ref,bound⟩ := ih
    refine ⟨(X i).pair Q,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact fst _ _
      exact (snd _ _).trans (ref j h)
    rw [Finset.sum_insert hi]
    exact (pair P _ _ _).trans (add_le_add le_rfl bound)

theorem sum (X : I → Cells Ω) (S : Finset I) (D Y : Cells Ω)
    (reads : ∀ x y, (∀ i ∈ S, y ∈ (X i).atPoint x) → y ∈ Y.atPoint x) :
    entropy P univ Y D ≤ ∑ i ∈ S, entropy P univ (X i) D := by
  obtain ⟨Q,ref,bound⟩ := gather P X S D
  have qr : Q.refines Y := fun x y hy => reads x y fun i hi => ref i hi x hy
  exact (monotone P qr D).trans bound

theorem joint (X D : Cells Ω) :
    entropy P univ X (blank Ω) ≤ entropy P univ D (blank Ω) + entropy P univ X D := by
  have h := balance P univ X (blank Ω) D
  rw [pair_unit,pair_unit] at h
  linarith only [h,entropy_nonneg P MeasurableSet.univ D X]

theorem signal (X D Y : Cells Ω) :
    entropy P univ X D ≤ entropy P univ X (D.pair Y) + entropy P univ Y D := by
  linarith only [balance P univ X D Y,
    entropy_nonneg P MeasurableSet.univ Y (D.pair X)]

end CutOverlaps.Dictionary.Shared

/-! The joint reading of all coordinate indices is
the full tuple. A single coordinate may be replaced
by any of its deterministic functions. -/

open MeasureTheory Set
namespace CutOverlaps.Dictionary.Shared
open Cells

variable {E : Type*} {m : ℕ} (p : Fin m → Law E)
    (P : Measure (Samples p)) [IsProbabilityMeasure P]

def index (i : Fin m) := label (fun x : Samples p => x i)

theorem marginal (law : Predict.marginals p P) (i : Fin m) :
    entropy P univ (index p i) (blank _) = price (p i).mass id := by
  refine Eq.trans ?_ (Predict.one_coordinate p P law i)
  rw [entropy,setIntegral_univ]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have h : P.real ((index p i).atPoint x) = (p i).weight (x i) := by
    rw [Law.weight,←law i,measureReal_def,measureReal_def,
      Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)]
    rfl
  simp only [score,pointCost,pair_unit,blank_at,univ_inter,h,probReal_univ,
    show bits 1 = 0 by simp [bits],sub_zero]

theorem together (D : Cells (Samples p)) :
    entropy P univ (label id) D ≤ ∑ i, entropy P univ (index p i) D :=
  sum P (index p) Finset.univ D _ (fun _ _ h => funext fun i => h i (Finset.mem_univ i))

theorem all (law : Predict.marginals p P) (D : Cells (Samples p)) :
    ∑ i, cmi P (index p i) D (blank _) ≤
      entropy P univ D (blank _) + (Frames.separate p - price P id) := by
  simp only [cmi,pair_unit,Finset.sum_sub_distrib,marginal p P law]
  unfold Frames.separate price
  linarith only [joint P (label id) D,together p P D]

theorem selected (law : Predict.marginals p P)
    (D : Cells (Samples p)) (S : Finset (Fin m)) (X : Fin m → Cells (Samples p))
    (ref : ∀ i ∈ S, (index p i).refines (X i)) :
    ∑ i ∈ S, cmi P (X i) D (blank _) ≤
      entropy P univ D (blank _) + (Frames.separate p - price P id) := by
  refine le_trans ?_ (all p P law D)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun i _ _ => cmi_nonneg P (index p i) D (blank _)))
  exact Finset.sum_le_sum fun i hi => cmi_weaken P ((snd _ _).trans (ref i hi))

end CutOverlaps.Dictionary.Shared
