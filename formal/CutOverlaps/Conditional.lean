import CutOverlaps.Cells

/-! Conditional entropy in bits, multiplied by the mass of an
event B. The formula uses the unnormalized measure on B and remains
well defined on null events. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def pointCost (B : Set Ω) (P : Cells Ω) (x : Ω) := bits (μ.real (B ∩ P.atPoint x))

def score (B : Set Ω) (X Y : Cells Ω) (x : Ω) :=
  pointCost μ B (Y.pair X) x - pointCost μ B Y x

def entropy (B : Set Ω) (X Y : Cells Ω) :=
  ∫ x in B, score μ B X Y x ∂μ

theorem cost_integrable (B : Set Ω) (P : Cells Ω) : Integrable (pointCost μ B P) μ :=
  P.integrable μ (fun U => bits (μ.real (B ∩ U)))

theorem score_integrable (B : Set Ω) (X Y : Cells Ω) : Integrable (score μ B X Y) μ :=
  (cost_integrable μ B (Y.pair X)).sub (cost_integrable μ B Y)

theorem score_row (X Y : Cells Ω) {T : Set Ω} (hT : MeasurableSet T)
    (D R : Set Ω) (same : ∀ x ∈ T, Y.atPoint x = R) :
    (∫ x in T, score μ D X Y x ∂μ) =
      ∑ U ∈ X.parts, μ.real (T ∩ U) *
        (bits (μ.real ((D ∩ R) ∩ U)) - bits (μ.real (D ∩ R))) := by
  rw [X.integral_sum μ hT (score_integrable μ D X Y)]
  refine Finset.sum_congr rfl fun U hU => ?_
  have e : EqOn (score μ D X Y)
      (fun _ => bits (μ.real ((D ∩ R) ∩ U)) - bits (μ.real (D ∩ R))) (T ∩ U) := by
    intro x hx
    simp only [score,pointCost,pair,same x hx.1,X.eq_of_mem hU hx.2,inter_assoc]
  rw [setIntegral_congr_fun (hT.inter (X.part_meas hU)) e,setIntegral_const,smul_eq_mul]

theorem own_row (X Y : Cells Ω) {B U : Set Ω} (hB : MeasurableSet B) (hU : U ∈ Y.parts) :
    (∫ x in B ∩ U, score μ B X Y x ∂μ) =
      ∑ W ∈ X.parts, μ.real ((B ∩ U) ∩ W) *
        (bits (μ.real ((B ∩ U) ∩ W)) - bits (μ.real (B ∩ U))) :=
  score_row μ X Y (hB.inter (Y.part_meas hU)) B U (fun _ hx => Y.eq_of_mem hU hx.2)

theorem entropy_nonneg {B : Set Ω} (hB : MeasurableSet B) (X Y : Cells Ω) :
    0 ≤ entropy μ B X Y := by
  rw [entropy,Y.integral_sum μ hB (score_integrable μ B X Y)]
  refine Finset.sum_nonneg fun U hU => ?_
  rw [own_row μ X Y hB hU]
  refine Finset.sum_nonneg fun W _ => ?_
  rcases eq_or_lt_of_le (show 0 ≤ μ.real ((B ∩ U) ∩ W) from measureReal_nonneg) with e|p
  · rw [←e,zero_mul]
  have h := Real.log_le_log p (measureReal_mono inter_subset_left)
  exact mul_nonneg p.le (sub_nonneg.mpr (div_le_div_of_nonneg_right (neg_le_neg h)
    log_two_pos.le))

theorem balance (B : Set Ω) (X Y Z : Cells Ω) :
    entropy μ B X Y + entropy μ B Z (Y.pair X) =
      entropy μ B Z Y + entropy μ B X (Y.pair Z) := by
  unfold entropy
  rw [←integral_add (score_integrable μ B X Y).integrableOn
      (score_integrable μ B Z (Y.pair X)).integrableOn,
    ←integral_add (score_integrable μ B Z Y).integrableOn
      (score_integrable μ B X (Y.pair Z)).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : ((Y.pair X).pair Z).atPoint x = ((Y.pair Z).pair X).atPoint x := by
    simp only [pair,inter_assoc,inter_comm]
  simp only [score,pointCost,e]
  ring

end CutOverlaps.Cells
