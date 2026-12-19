import MultiplicativeConvolutions.FineDisplacementDetection
import MultiplicativeConvolutions.UniformJumpBitInformation
import MultiplicativeConvolutions.CoarseShiftInformation
import MultiplicativeConvolutions.FairBitNesting
import MultiplicativeConvolutions.GeneralIntegerShiftCoarsening

/-! Detect a separated pair of prefixes using the same original suffix
law at fine resolution; the average coarse observation tells almost
nothing about the bit. -/
noncomputable section
namespace MultiplicativeConvolutions.QuantitativeJumpBit
open MeasureTheory Filter Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FairBitCoarsenedInformation
open MultiplicativeConvolutions.DisplacementForcesEntropy
open MultiplicativeConvolutions.FineDisplacementDetection
open MultiplicativeConvolutions.UniformJumpBitInformation
open MultiplicativeConvolutions.CoarseShiftInformation
open MultiplicativeConvolutions.FairBitNesting
open MultiplicativeConvolutions.GeneralIntegerShiftCoarsening
open scoped Classical BigOperators ENNReal

variable {J : Type*} [Fintype J]

def fineBitObservations (q r : ℕ) (a : J→ℝ) (i : Fin q) : (J→ℝ)→GridWord J r :=
  shiftedFineLabel r ((q:ℝ)^2+1) a (fun _=>(i.val:ℝ)/q)

def coarseBitObservations (q r : ℕ) (a : J→ℝ) (i : Fin q) : (J→ℝ)→GridWord J r :=
  shiftedCoarseLabel q r i ∘ (fun x j=>(x j+a j)/((q:ℝ)^2+1))

def jumpBitSum (μ : Measure (J→ℝ)) (q r s : ℕ) (a b : J→ℝ) : ℝ :=
  ∑ i : Fin q,
    (fairBitInformation (obsWeight μ (fineBitObservations q r a i)) (obsWeight μ (fineBitObservations q r b i))-
      fairBitInformation (obsWeight μ (coarseBitObservations q s a i)) (obsWeight μ (coarseBitObservations q s b i)))

set_option maxHeartbeats 1600000 in
theorem quantitative_jump_bit (δ : ℝ) (hδ : 0<δ) :
    ∃ κ : ℝ,0<κ ∧ ∀ (μ : Measure (J→ℝ)) [IsProbabilityMeasure μ]
      (q r s : ℕ) (_hq : 0<q) (a b : J→ℝ),
      (((q:ℝ)^2+1)⁻¹≤δ) →
      (∀ j,|a j-b j|/((q:ℝ)^2+1)<1/(q:ℝ)) →
      (∀ i : Fin q, ∀ᵐ x ∂μ,∀ j,-(r:ℝ)≤((q:ℝ)^2+1)*(x j+a j)+(i.val:ℝ)/q ∧
        ((q:ℝ)^2+1)*(x j+a j)+(i.val:ℝ)/q≤r) →
      (∀ i : Fin q, ∀ᵐ x ∂μ,∀ j,-(r:ℝ)≤((q:ℝ)^2+1)*(x j+b j)+(i.val:ℝ)/q ∧
        ((q:ℝ)^2+1)*(x j+b j)+(i.val:ℝ)/q≤r) →
      (¬∃ π : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure π ∧ π.map Prod.fst=μ ∧
        π.map Prod.snd=μ ∧π.real (badDisplacement (a-b) δ)≤δ) →
      (Fintype.card J:ℝ)*Real.log 2≤(q:ℝ)*κ/2 →
      (q:ℝ)*κ/2≤jumpBitSum μ q r s a b := by
  obtain ⟨κ,hκ,hUniform⟩ := fairBitInformation_uniform_in_alphabet hδ
  refine ⟨κ,hκ,?_⟩
  intro μ hμ q r s hq a b hFine hClose ha hb hNo hBudget
  letI := hμ
  have hM : (0:ℝ)<(q:ℝ)^2+1 := by positivity
  have hFine' (i : Fin q) : κ≤fairBitInformation (obsWeight μ (fineBitObservations q r a i))
      (obsWeight μ (fineBitObservations q r b i)) := by
    let x := fineBitObservations q r a i
    let y := fineBitObservations q r b i
    exact hUniform (GridWord J r) (obsWeight μ x) (obsWeight μ y)
      (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg)
      (obsWeight_sum μ x (measurable_shiftedFineLabel r _ a _))
      (obsWeight_sum μ y (measurable_shiftedFineLabel r _ b _))
      (fine_displacement_remainder μ δ ((q:ℝ)^2+1) hM hFine r a b _ (ha i) (hb i) hNo).le
  let x (y : J→ℝ) (j : J) := (y j+a j)/((q:ℝ)^2+1)
  let y (y : J→ℝ) (j : J) := (y j+b j)/((q:ℝ)^2+1)
  have hX : Measurable x := measurable_pi_lambda _ fun j=>((measurable_pi_apply j).add measurable_const).div_const _
  have hY : Measurable y := measurable_pi_lambda _ fun j=>((measurable_pi_apply j).add measurable_const).div_const _
  have hXY (z : J→ℝ) (j : J) : |x z j-y z j|<1/(q:ℝ) := by
    unfold x y
    rw [←sub_div,abs_div,abs_of_pos hM,show z j+a j-(z j+b j)=a j-b j by ring]
    exact hClose j
  have hCoarse := coarse_shift_information_total μ q s hq x y hX hY (Eventually.of_forall hXY)
  have hFsum : (q:ℝ)*κ≤∑ i : Fin q,fairBitInformation (obsWeight μ (fineBitObservations q r a i))
      (obsWeight μ (fineBitObservations q r b i)) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i : Fin q => fun _=>hFine' i) :
        ∑ _i : Fin q,κ≤∑ i : Fin q,fairBitInformation (obsWeight μ (fineBitObservations q r a i))
          (obsWeight μ (fineBitObservations q r b i)))
  change (∑ i : Fin q,fairBitInformation (obsWeight μ (coarseBitObservations q s a i))
      (obsWeight μ (coarseBitObservations q s b i)))≤_ at hCoarse
  unfold jumpBitSum
  rw [Finset.sum_sub_distrib]
  linarith only [hBudget,hFsum,hCoarse]

end MultiplicativeConvolutions.QuantitativeJumpBit
