import CutOverlaps.Prediction

/-! Revealing membership in a measurable event costs at most one
bit. Splitting costs are expressed in unnormalized entropies so
that no positivity condition on the event is required. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {B : Set Ω}

theorem flag_size (hB : MeasurableSet B) : (flag B hB).parts.card ≤ 2 := by
  have sub : (flag B hB).parts ⊆ ({B,Bᶜ} : Finset (Set Ω)) := by
    intro U hu
    obtain ⟨x,rfl⟩ := (flag B hB).represented hu
    by_cases h : x ∈ B <;> simp [flag,h]
  refine (Finset.card_le_card sub).trans ?_
  exact (Finset.card_insert_le _ _).trans (by simp)

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem binary_bound (X Y : Cells Ω) (hX : X.parts.card ≤ 2) :
    entropy μ univ X Y ≤ μ.real univ := by
  have h := log_two_pos
  have half : bits (1/2) = 1 := by
    rw [bits,one_div,Real.log_inv,neg_neg,div_self h.ne']
  have one : ∑ _ ∈ X.parts, (1/2:ℝ) ≤ 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have a : (X.parts.card:ℝ) ≤ 2 := by exact_mod_cast hX
    linarith
  rw [entropy,Y.integral_sum μ MeasurableSet.univ (score_integrable μ univ X Y)]
  refine le_trans ?_ (Y.mass_sum μ MeasurableSet.univ).le
  refine Finset.sum_le_sum fun U hU => ?_
  rw [own_row μ X Y MeasurableSet.univ hU]
  have total := X.mass_sum μ (MeasurableSet.univ.inter (Y.part_meas hU))
  have a := gibbs_row X.parts (fun _ _ => measureReal_nonneg) total
    (fun _ _ => by norm_num : ∀ _ ∈ X.parts, (0:ℝ) ≤ 1/2) one
    (fun _ _ _ => by norm_num)
  refine a.trans_eq ?_
  simp only [half,mul_one]
  exact total

theorem flag_split (hB : MeasurableSet B) (X Y : Cells Ω) :
    entropy μ univ X (Y.pair (flag B hB)) = entropy μ B X Y + entropy μ Bᶜ X Y := by
  let Z := Y.pair (flag B hB)
  unfold entropy
  rw [setIntegral_univ,←integral_add_compl hB (score_integrable μ univ X Z)]
  congr 1
  · refine setIntegral_congr_fun hB fun x hx => ?_
    simp only [Z,score,pointCost,pair,flag,hx,if_true,univ_inter,
      inter_comm (Y.atPoint x) B,inter_assoc]
    rw [inter_left_comm]
  · refine setIntegral_congr_fun hB.compl fun x hx => ?_
    have e : x ∉ B := hx
    simp only [Z,score,pointCost,pair,flag,e,if_false,univ_inter,
      inter_comm (Y.atPoint x) Bᶜ,inter_assoc]
    rw [inter_left_comm]

theorem reveal (hB : MeasurableSet B) (X Y R : Cells Ω) (rY : R.refines Y)
    (rX : R.refines X) :
    entropy μ univ X Y ≤ entropy μ B X Y + entropy μ Bᶜ X Y +
      (entropy μ univ (flag B hB) Y - entropy μ univ (flag B hB) R) := by
  have a := gain μ MeasurableSet.univ X Y (flag B hB) R rY rX
  rwa [flag_split μ hB] at a

end CutOverlaps.Cells
