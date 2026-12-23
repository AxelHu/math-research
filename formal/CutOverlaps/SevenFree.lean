import CutOverlaps.SevenTernary
import CutOverlaps.SevenDomain
import CutOverlaps.HistorySetsShape

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

variable {A : Type*}

theorem expansion (ι : A → Letters) (n : ℕ) (w : Path A) (z : ℂ) :
    (3:ℂ)^n * Components.composeMaps (fun i => f (ι i)) n w z = z + offset n (ι ∘ w) := by
  induction n generalizing z with
  | zero =>
    have e : offset 0 (ι ∘ w) = 0 := by
      apply Complex.ext <;> simp [offset,code]
    simp [Components.composeMaps,e]
  | succ n ih =>
    rw [Components.composeMaps,Function.comp_apply,pow_succ',mul_assoc,ih,offset_step,
      Function.comp_apply,f]
    ring

theorem free_of (ι : A → Letters) (hi : Function.Injective ι) :
    Free disc (fun i => f (ι i)) := by
  intro n w v eq
  have e := eq in_disc
  have d : offset n (ι ∘ w) = offset n (ι ∘ v) := by
    apply add_left_cancel (a := (0:ℂ))
    rw [← expansion,← expansion,e]
  funext j
  exact hi (congrFun (decode d) j)

theorem large_free : Free disc f := free_of id Function.injective_id
theorem small_free : Free disc six := free_of some (fun _ _ => Option.some.inj)

end CutOverlaps.Seven
