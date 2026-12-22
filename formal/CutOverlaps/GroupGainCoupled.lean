import CutOverlaps.GroupGainPair

/-! The two observations use independent old draws and the *same*
new draw. No independence between the two new increments is assumed. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain
open Dictionary Cells

variable {X Y B : Type*}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
  (Q : Measure B) [IsProbabilityMeasure Q]
  (u : X → ℤ) (v : Y → ℤ)

def coupled (s t : B → ℤ) (z : (X × Y) × B) :=
  (u z.1.1 + s z.2, v z.1.2 + t z.2)

def gap (z : X × Y) := u z.1 - v z.2

theorem paired_bound (s t : B → ℤ) :
    cost ((μ.prod ν).prod Q) (coupled u v s t) ≤
      joined μ Q u s + joined ν Q v t := by
  let P := (μ.prod ν).prod Q
  let a (z : (X × Y) × B) := u z.1.1 + s z.2
  let b (z : (X × Y) × B) := v z.1.2 + t z.2
  have pair : label (coupled u v s t) = (label a).pair (label b) := by
    apply Cells.ext
    intro z
    ext w
    exact (Prod.mk.injEq _ _ _ _).to_iff
  have fst : MeasurePreserving Prod.fst (μ.prod ν) μ := ⟨measurable_fst,Measure.fst_prod⟩
  have snd : MeasurePreserving Prod.snd (μ.prod ν) ν := ⟨measurable_snd,Measure.snd_prod⟩
  have left : cost P a = joined μ Q u s :=
    cost_map _ _ (fst.prod (MeasurePreserving.id Q)) (fun z => u z.1 + s z.2)
  have right : cost P b = joined ν Q v t :=
    cost_map _ _ (snd.prod (MeasurePreserving.id Q)) (fun z => v z.1 + t z.2)
  rw [← left,← right]
  unfold cost Dictionary.price
  rw [pair]
  exact Shared.pair P _ _ _

theorem coupled_bound (s t : B → ℤ) :
    joined (μ.prod ν) Q (gap u v) (fun b => s b - t b) - cost (μ.prod ν) (gap u v) ≤
      joined μ Q u s + joined ν Q v t - (cost μ u + cost ν v) := by
  let P := (μ.prod ν).prod Q
  let X₁ := label (fun z : (X × Y) × B => gap u v z.1 + (s z.2 - t z.2))
  let X₂ := label (coupled u v s t)
  let R := label (Prod.snd : (X × Y) × B → B)
  have ref : X₂.refines X₁ := by
    intro z w hw
    have e : coupled u v s t w = coupled u v s t z := hw
    simp only [coupled,Prod.mk.injEq] at e
    change gap u v w.1 + (s w.2 - t w.2) = gap u v z.1 + (s z.2 - t z.2)
    unfold gap
    linarith only [e.1,e.2]
  have h := cmi_weaken P (Y := R) (((blank _).snd X₂).trans ref)
  rw [cmi,cmi,pair_unit] at h
  have old : entropy P univ X₂ R = cost μ u + cost ν v := by
    rw [← cost_pair μ ν u v]
    apply given_right
    intro x x' b
    simp [coupled]
  have diff : entropy P univ X₁ R = cost (μ.prod ν) (gap u v) :=
    shift (μ.prod ν) Q (gap u v) (fun b => s b - t b)
  rw [old,diff] at h
  exact h.trans (sub_le_sub (paired_bound μ ν Q u v s t) le_rfl)

end CutOverlaps.GroupGain
