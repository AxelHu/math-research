import MobiusOverlaps.Splice
import Mathlib.MeasureTheory.Measure.Real

/-! Probabilities of prefixes and fixed-length continuations on
the two-sided process. Block positions start at zero. -/

noncomputable section
open MeasureTheory Set
namespace MobiusOverlaps.Cuts

abbrev Word (A : Type*) (n : ℕ) := Fin n → A

variable {A : Type*} [MeasurableSpace A]

def block (b n : ℕ) (x : Path A) : Word A n :=
  fun i => x ((b : ℤ) + i.val)

def cylinder {n : ℕ} (b : ℕ) (v : Word A n) : Set (Path A) :=
  {x | block b n x = v}

def prefixEvent {b : ℕ} (f : Word A b → Prop) : Set (Path A) :=
  {x | f (block 0 b x)}

theorem measurable_block (b n : ℕ) : Measurable (block (A := A) b n) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable [MeasurableSingletonClass A]

theorem cylinder_measurable {n : ℕ} (b : ℕ) (v : Word A n) : MeasurableSet (cylinder b v) :=
  measurable_block b n (measurableSet_singleton v)

theorem prefix_measurable [Finite A] {b : ℕ} (f : Word A b → Prop) :
    MeasurableSet (prefixEvent f) :=
  measurable_block 0 b (Set.toFinite {u | f u}).measurableSet

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem before_splice (b : ℕ) (x y : Path A) :
    block 0 b (splice b (x,y)) = block 0 b x := by
  funext i
  have h : (0:ℤ) + i.val < b := by omega
  simp only [block,splice,Nat.cast_zero,h,if_true]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem after_splice (b n : ℕ) (x y : Path A) :
    block b n (splice b (x,y)) = block b n y := by
  funext i
  have h : ¬(b:ℤ) + i.val < b := by omega
  simp only [block,splice,h,if_false]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shorter_prefix {x y : Path A} {b c : ℕ} (bc : b ≤ c)
    (h : block 0 c x = block 0 c y) : block 0 b x = block 0 b y := by
  funext i
  exact congrFun h ⟨i.val,i.isLt.trans_le bc⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem inside_prefix {x y : Path A} {b n c : ℕ} (bc : b+n ≤ c)
    (h : block 0 c x = block 0 c y) : block b n x = block b n y := by
  funext i
  have e := congrFun h ⟨b+i.val,by omega⟩
  simpa [block] using e

namespace Process

variable (p : Process A)

omit [MeasurableSingletonClass A] in
theorem cut_ac (b : ℤ) : joint p.law b ≪ p.law := by
  have h := p.cut.map (measurable_shift (-b))
  rwa [p.shift_joint,p.stationary] at h

theorem fixed_marginal {n : ℕ} (b : ℕ) (v : Word A n) :
    p.law.real (cylinder b v) = p.law.real (cylinder 0 v) := by
  have pre : shift (b:ℤ) ⁻¹' cylinder 0 v = cylinder b v := by
    ext x
    have e : block 0 n (shift b x) = block b n x := by
      funext i
      simp [shift,block,add_comm]
    exact show block 0 n (shift b x) = v ↔ block b n x = v by rw [e]
  rw [←pre,measureReal_def,←Measure.map_apply (measurable_shift _) (cylinder_measurable _ _),
    p.stationary,measureReal_def]

theorem independent_tail [Finite A] {b n : ℕ} (f : Word A b → Prop) (v : Word A n) :
    (joint p.law b).real (prefixEvent f ∩ cylinder b v) =
      p.law.real (prefixEvent f) * p.law.real (cylinder 0 v) := by
  have pre : splice (b:ℤ) ⁻¹' (prefixEvent f ∩ cylinder b v) =
      prefixEvent f ×ˢ cylinder b v := by
    ext ⟨x,y⟩
    change (f (block 0 b (splice b (x,y))) ∧ block b n (splice b (x,y)) = v) ↔
      f (block 0 b x) ∧ block b n y = v
    rw [before_splice,after_splice]
  rw [joint,measureReal_def,Measure.map_apply (measurable_splice _)
    ((prefix_measurable f).inter (cylinder_measurable _ _)),pre]
  exact (measureReal_prod_prod _ _).trans
    (congrArg (p.law.real (prefixEvent f) * ·) (p.fixed_marginal b v))

end Process
end MobiusOverlaps.Cuts
