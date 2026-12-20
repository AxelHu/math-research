import MobiusOverlaps.Blocking
import MobiusOverlaps.Window

/-! Null sections of a spliced law, with either half held fixed.
The sections are taken on path space and include the whole other
half, not only a finite marginal. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] (p : Process A) {S : Set (Path A)}

theorem joint_null (b : ℤ) (hs : MeasurableSet S) :
    joint p.law b S = 0 ↔ ∀ᵐ x ∂p.law, p.law {y | splice b (x,y) ∈ S} = 0 := by
  rw [joint,Measure.map_apply (measurable_splice _) hs,
    Measure.measure_prod_null (hs.preimage (measurable_splice b))]
  rfl

theorem joint_null_right (b : ℤ) (hs : MeasurableSet S) :
    joint p.law b S = 0 ↔ ∀ᵐ y ∂p.law, p.law {x | splice b (x,y) ∈ S} = 0 := by
  have e : joint p.law b = (p.law.prod p.law).map (splice b ∘ Prod.swap) := by
    rw [←Measure.map_map (measurable_splice _) measurable_swap,Measure.prod_swap,joint]
  have m := (measurable_splice (A := A) b).comp measurable_swap
  rw [e,Measure.map_apply m hs,Measure.measure_prod_null (hs.preimage m)]
  rfl

theorem left_pair_null {C T : Set (Path A)} (c : p.law C ≠ 0) {b : ℤ} (hs : MeasurableSet S)
    (h : p.law S = 0) (sub : ∀ x ∈ C, ∀ y ∈ T, splice b (x,y) ∈ S) : p.law T = 0 := by
  have a := p.cut_ac b h
  rw [joint,Measure.map_apply (measurable_splice _) hs] at a
  have e : (p.law.prod p.law) (C ×ˢ T) = 0 :=
    measure_mono_null (fun _ hz => sub _ hz.1 _ hz.2) a
  rw [Measure.prod_prod] at e
  exact (mul_eq_zero.mp e).resolve_left c

theorem right_pair_null {C T : Set (Path A)} (c : p.law C ≠ 0) {b : ℤ} (hs : MeasurableSet S)
    (h : p.law S = 0) (sub : ∀ x ∈ T, ∀ y ∈ C, splice b (x,y) ∈ S) : p.law T = 0 := by
  have a := p.cut_ac b h
  rw [joint,Measure.map_apply (measurable_splice _) hs] at a
  have e : (p.law.prod p.law) (T ×ˢ C) = 0 :=
    measure_mono_null (fun _ hz => sub _ hz.1 _ hz.2) a
  rw [Measure.prod_prod] at e
  exact (mul_eq_zero.mp e).resolve_right c

theorem symbol_nonnull [MeasurableSingletonClass A] (hp : p.Positive) (b : ℤ) (c : A) :
    p.law {x | x b = c} ≠ 0 := by
  have m : MeasurableSet {x : Path A | x 0 = c} :=
    (show Measurable (fun x : Path A => x 0) from measurable_pi_apply _) (measurableSet_singleton c)
  have e := p.shift_measure m b
  have pre : shift b ⁻¹' {x : Path A | x 0 = c} = {x | x b = c} := by
    ext x
    simp [shift]
  rw [pre] at e
  intro h
  apply (hp c).ne'
  rw [← e,measureReal_def,h,ENNReal.toReal_zero]

end MobiusOverlaps.Cuts.Process
