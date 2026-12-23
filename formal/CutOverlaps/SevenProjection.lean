import CutOverlaps.SevenPressure
import CutOverlaps.HistoryVarFinal
import CutOverlaps.HistoryRouteExact

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

open History History.Tail History.Sim Variation Module
variable {A J : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def ratio (_ : A) : ℝ := 1/3
def move (ι : A → Letters) (i : A) := digit (ι i) / 3

theorem representation (ι : A → Letters) {F : OpenFamily disc (fun i => f (ι i))}
    (c : Core F carpet) : Formula disc carpet (fun i => f (ι i)) ratio (move ι) := by
  refine chart c (h := id) analyticOnNhd_id Function.injective_id.injOn _ _ ?_
  intro i z _
  simp only [id,ratio,move,f,Complex.ofReal_div,Complex.ofReal_one]
  push_cast
  ring

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem clock (p : Law A) : p.chi ratio = Real.log 3 / Real.log 2 := by
  simp [Law.chi,ratio,CutOverlaps.bits,Real.log_inv]

theorem one_letter [Fintype J] [Nonempty J] (ι : A → Letters) (p : Law A)
    (V : Submodule ℝ ℂ) (d : A → J)
    (h : ∀ i j, d i = d j → move ι i - move ι j ∈ V) :
    p.rate (onQuotient ratio (move ι) V) ≤ Real.log (Fintype.card J) / Real.log 2 := by
  apply le_trans (p.rate_le _ (show 0 < 1 by decide))
  rw [Nat.cast_one,div_one,Law.cost]
  let e := fun w : Path A => w 0
  have m : Measurable e := measurable_pi_apply _
  have mp : MeasurePreserving e p.μ (p.μ.map e) := ⟨m,rfl⟩
  letI := Measure.isProbabilityMeasure_map (μ := p.μ) m.aemeasurable
  refine le_trans ?_ (Route.choices (p.μ.map e) d)
  change _ ≤ H _ (Dictionary.label d)
  rw [←pull mp]
  apply H_mono
  intro w v eq
  apply (observe _ _ _ _ _ _).mpr
  intro z
  change ratio (v 0) • z + move ι (v 0) - (ratio (w 0) • z + move ι (w 0)) ∈ V
  rw [show ratio (v 0) = ratio (w 0) from rfl,add_sub_add_left_eq_sub]
  exact h _ _ eq

def horizontal : Submodule ℝ ℂ := LinearMap.ker Complex.imLm
def vertical : Submodule ℝ ℂ := LinearMap.ker Complex.reLm

def row : Letters → Fin 2
  | none => 0
  | some i => i.2

theorem row_digit (i : Letters) : (digit i).im = 2 * (row i).val := by
  cases i <;> simp [digit,y,row]

theorem two (ι : A → Letters) (p : Law A) :
    p.rate (onQuotient ratio (move ι) horizontal) ≤ Real.log 2 / Real.log 2 := by
  have h := one_letter ι p horizontal (row ∘ ι) (by
    intro i j eq
    change (move ι i - move ι j).im = 0
    simp only [Function.comp_apply] at eq
    simp [move,div_eq_mul_inv,row_digit,eq])
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

theorem three (p : Law Grid) :
    p.rate (onQuotient ratio (move some) vertical) ≤ Real.log 3 / Real.log 2 := by
  have h := one_letter some p vertical Prod.fst (by
    intro i j eq
    change (move some i - move some j).re = 0
    simp [move,div_eq_mul_inv,rect,eq])
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using h

end CutOverlaps.Seven
