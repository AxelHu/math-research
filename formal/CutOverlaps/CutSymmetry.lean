import CutOverlaps.ShiftTotal

/-! Exchange one input between two independent tuples.
The unnormalised product measure has the same atom
weights after this involution, even on a product node. -/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps.Dictionary.Narrow

variable {E : Type*} {m : ℕ} (p : Fin m → Law E)

def copies : Measure (Samples p) := Measure.pi fun i => (p i).mass

instance : IsProbabilityMeasure (copies p) := by
  unfold copies
  infer_instance

def replace (i : Fin m) (x y : Samples p) : Samples p :=
  Function.update x i (y i)

theorem recover (i : Fin m) (x y : Samples p) :
    replace p i (replace p i x y) (replace p i y x) = x := by
  funext j
  by_cases e : j = i
  · subst j
    simp [replace]
  simp [replace,e]

def exchange (i : Fin m) : Samples p × Samples p ≃ Samples p × Samples p where
  toFun z := (replace p i z.1 z.2,replace p i z.2 z.1)
  invFun z := (replace p i z.1 z.2,replace p i z.2 z.1)
  left_inv z := Prod.ext (recover p i z.1 z.2) (recover p i z.2 z.1)
  right_inv z := Prod.ext (recover p i z.1 z.2) (recover p i z.2 z.1)

theorem atom (x : Samples p) :
    (copies p).real {x} = ∏ i, (p i).weight (x i) := by
  rw [copies,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  rfl

theorem preserve (i : Fin m) (x y : Samples p) :
    (copies p).real {replace p i x y} * (copies p).real {replace p i y x} =
      (copies p).real {x} * (copies p).real {y} := by
  simp only [atom,←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases e : j = i
  · subst j
    simp [replace,mul_comm]
  simp [replace,e]

end CutOverlaps.Dictionary.Narrow
