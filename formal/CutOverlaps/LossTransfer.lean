import CutOverlaps.ProjectionRare

/-! Conditional sampling can use different finite spaces. Equality of
all the scalar test means transports the entropy and every projected
entropy, and hence the loss on the fixed conditional law. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {F G J K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype G] [Fintype K]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → J)
    (Q : Measure G) [IsProbabilityMeasure Q] (Y : G → J)

theorem priced :
    price P X = ∫ x, bits (density P X (X x)) ∂P := by
  rw [price,entropy,setIntegral_univ]
  apply integral_congr_ae
  refine ae_of_all _ fun _ => ?_
  simp only [score,pointCost,pair_unit,blank_at,Set.univ_inter,probReal_univ,
    show bits 1 = 0 by simp [bits],sub_zero]
  rfl

theorem price_by_mean (same : ∀ f : J → ℝ, (∫ x, f (X x) ∂P) = ∫ y, f (Y y) ∂Q) :
    price P X = price Q Y := by
  have d : density P X = density Q Y := by
    funext a
    have h := same (fun z => if z = a then 1 else 0)
    have ix : (fun x => if X x = a then (1:ℝ) else 0) =
        ({x | X x = a} : Set F).indicator (fun _ => (1:ℝ)) := by
      funext x
      simp only [Set.indicator,Set.mem_setOf_eq]
    have iy : (fun y => if Y y = a then (1:ℝ) else 0) =
        ({y | Y y = a} : Set G).indicator (fun _ => (1:ℝ)) := by
      funext y
      simp only [Set.indicator,Set.mem_setOf_eq]
    rw [ix,iy,integral_indicator (Set.to_countable _).measurableSet,
      integral_indicator (Set.to_countable _).measurableSet,setIntegral_const,
      setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
    exact h
  rw [priced,priced,d]
  exact same (fun z => bits (density Q Y z))

variable (Z : F → Space K) (W : G → Space K)

theorem loss_by_mean (k : ℕ) (δ : ℝ)
    (same : ∀ f : Space K → ℝ, (∫ x, f (Z x) ∂P) = ∫ y, f (W y) ∂Q) :
    directionLoss P Z k δ = directionLoss Q W k δ := by
  refine loss_congr P Z k δ Q W ?_ ?_
  · exact price_by_mean P _ Q _ fun f => same (fun x => f ((Natural.grid K).cell k x))
  exact fun u => price_by_mean P _ Q _ fun f =>
    same (fun x => f ((Natural.grid K).cell k (project u x)))

variable {E L : Type*} (p : Law E) (f : E → L) (i : Fin p.size)

theorem part_integral (g : E → ℝ) :
    (∫ z, g ((partLaw p f i).value z) ∂(partLaw p f i).mass) =
      Cell.average p f g (p.value i) := by
  rw [Law.integrate,Cell.weights]
  exact row_mean p f i g

theorem part_loss (k : ℕ) (δ : ℝ) (V : E → Space K)
    (same : ∀ g : Space K → ℝ, (∫ x, g (Z x) ∂P) =
      Cell.average p f (fun z => g (V z)) (p.value i)) :
    directionLoss P Z k δ = directionLoss (partLaw p f i).mass
      (fun x => V ((partLaw p f i).value x)) k δ := by
  apply loss_by_mean
  intro g
  exact (same g).trans (part_integral p f i (fun z => g (V z))).symm

end CutOverlaps.Dictionary.Packet
