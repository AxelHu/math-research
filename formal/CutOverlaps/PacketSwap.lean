import CutOverlaps.PacketSelection

/-! The atom exchange on a deterministic subcollection verifies
independence even when the reference law has repeated values. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory Cells
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P]

theorem exchange_independence (e : F × F ≃ F × F)
    (fixed : ∀ x y, P.real {(e (x,y)).1} * P.real {(e (x,y)).2} =
      P.real {x} * P.real {y}) (X Y : Cells F)
    (keep : ∀ x y, X.atPoint (e (x,y)).1 = X.atPoint x)
    (move : ∀ x y, Y.atPoint (e (x,y)).2 = Y.atPoint x) :
    Separate P X Y := by
  intro z
  let A := Y.atPoint z
  let B := X.atPoint z
  let f := A.indicator (fun _ => (1 : ℝ))
  let g := B.indicator (fun _ => (1 : ℝ))
  have hA : P.real A = ∫ x in Set.univ, f x ∂P := by
    rw [setIntegral_univ]
    exact (integral_indicator_one (Y.meas z)).symm
  have hB : P.real B = ∫ x in Set.univ, g x ∂P := by
    rw [setIntegral_univ]
    exact (integral_indicator_one (X.meas z)).symm
  have h : P.real (A ∩ B) = (∫ x in Set.univ, g x * f x ∂P) *
      (∫ _ in Set.univ, (1:ℝ) ∂P) := by
    rw [setIntegral_univ,setIntegral_univ,integral_const,probReal_univ,one_smul,mul_one,
      ←integral_indicator_one ((Y.meas z).inter (X.meas z))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (A ∩ B).indicator (fun _ => (1:ℝ)) x = _
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [f,g,Set.indicator,ha,hb]
  change P.real (A ∩ B) = P.real A * P.real B
  rw [h,hA,hB,mul_comm (∫ x in Set.univ, f x ∂P),Narrow.double,Narrow.double]
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨x,y⟩
  have mem (Z : Cells F) (s : F) : s ∈ Z.atPoint z ↔ Z.atPoint s = Z.atPoint z :=
    ⟨fun h => Z.stable h, fun h => by rw [←h]; exact Z.mem _⟩
  have ha : (e (x,y)).2 ∈ A ↔ x ∈ A := by
    change _ ∈ Y.atPoint z ↔ x ∈ Y.atPoint z
    rw [mem,mem,move]
  have hb : (e (x,y)).1 ∈ B ↔ x ∈ B := by
    change _ ∈ X.atPoint z ↔ x ∈ X.atPoint z
    rw [mem,mem,keep]
  simp only [Narrow.weight,Measure.restrict_univ,fixed,g,f,Set.indicator,ha,hb,mul_one]

variable {E : Type*} {m : ℕ} (p : Fin m → Law E) (S : Finset (Fin m))

def cross (x y : Samples p) (i : Fin m) := if i ∈ S then x i else y i

def splitPair : ((F × Samples p) × F × Samples p) ≃ ((F × Samples p) × F × Samples p) where
  toFun z := ((z.1.1,cross p S z.1.2 z.2.2),(z.2.1,cross p S z.2.2 z.1.2))
  invFun z := ((z.1.1,cross p S z.1.2 z.2.2),(z.2.1,cross p S z.2.2 z.1.2))
  left_inv := by
    intro z
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;>
      funext i <;> by_cases e : i ∈ S <;> simp [cross,e]
  right_inv := by
    intro z
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_) <;>
      funext i <;> by_cases e : i ∈ S <;> simp [cross,e]

omit [MeasurableSingletonClass F] [Fintype F] [IsProbabilityMeasure P] in
theorem split_probability (x y : F × Samples p) :
    (P.prod (Narrow.copies p)).real {((splitPair p S) (x,y)).1} *
      (P.prod (Narrow.copies p)).real {((splitPair p S) (x,y)).2} =
    (P.prod (Narrow.copies p)).real {x} * (P.prod (Narrow.copies p)).real {y} := by
  have h (z : F × Samples p) : (P.prod (Narrow.copies p)).real {z} =
      P.real {z.1} * (∏ i, (p i).weight (z.2 i)) := by
    rw [←Narrow.atom,←measureReal_prod_prod,Set.singleton_prod_singleton]
  rw [h,h,h,h]
  change (P.real {x.1} * ∏ i, (p i).weight (cross p S x.2 y.2 i)) *
      (P.real {y.1} * ∏ i, (p i).weight (cross p S y.2 x.2 i)) = _
  rw [mul_mul_mul_comm,mul_mul_mul_comm (P.real {x.1})
    (∏ i, (p i).weight (x.2 i)),←prod_mul_distrib,←prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [cross,hi,mul_comm]

end CutOverlaps.Dictionary.Packet
