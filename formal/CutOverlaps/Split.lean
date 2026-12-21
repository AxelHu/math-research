import CutOverlaps.ExteriorSigma
import MobiusOverlaps.Bidirectional

/-! Splitting before and after the target word. The word has its
actual marginal. Its complement has the law of a single cut, and
the two are independent. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

def bothCuts (n : ℕ) (i : ℕ) : ℤ := if i = 0 then 0 else n

variable {A : Type*} [MeasurableSpace A] (p : Process A)

def split (n : ℕ) := p.reference (bothCuts n) 2

instance split_probability (n : ℕ) : IsProbabilityMeasure (split p n) :=
  Process.reference_probability _ _ _

theorem from_split [Countable A] :
    Uniformly (split p) (fun _ => p.law) := p.reverse_many bothCuts 2

theorem split_eq (n : ℕ) :
    split p n = ((joint p.law 0).prod p.law).map (splice n) := rfl

variable {n : ℕ}

omit [MeasurableSpace A] in
theorem splice_off (n : ℕ) (x y z : Path A) :
    Cells.agreeOff n (splice n (x,z)) (splice n (splice 0 (x,y),z)) := by
  intro i hi
  rcases hi with l|r
  · have e : i < (n:ℤ) := by omega
    simp only [splice,l,e,if_true]
  · simp only [splice,not_lt.mpr r,if_false]

def slab (n : ℕ) (S : Set (Path A)) (z : Path A) :=
  (fun x => (x,z)) ⁻¹' (splice (n:ℤ) ⁻¹' S)

theorem slab_measurable {S : Set (Path A)} (hS : MeasurableSet S) (z : Path A) :
    MeasurableSet (slab n S z) :=
  (measurable_id.prodMk measurable_const) (measurable_splice n hS)

variable {F : Cells (Path A)} {S : Set (Path A)}

theorem exterior_mem (hF : Cells.exterior n F) (hS : S ∈ F.parts) (x y z : Path A) :
    splice n (splice 0 (x,y),z) ∈ S ↔ splice n (x,z) ∈ S := by
  have e := F.stable (hF _ _ (splice_off n x y z))
  constructor
  · intro h
    rw [←F.eq_of_mem hS h,e]
    exact F.mem _
  · intro h
    rw [←F.eq_of_mem hS h,←e]
    exact F.mem _

variable [MeasurableSingletonClass A]

theorem split_slab (hF : Cells.exterior n F) (hS : S ∈ F.parts)
    (w : Word A n) (z : Path A) :
    joint p.law 0 (slab n (S ∩ wordEvent w) z) =
      p.law (slab n S z) * p.law (wordEvent w) := by
  have eq : splice 0 ⁻¹' slab n (S ∩ wordEvent w) z = slab n S z ×ˢ wordEvent w := by
    ext ⟨x,y⟩
    change (splice n (splice 0 (x,y),z) ∈ S ∧
      block 0 n (splice n (splice 0 (x,y),z)) = w) ↔
      splice n (x,z) ∈ S ∧ block 0 n y = w
    have a : block 0 n (splice 0 (x,y)) = block 0 n y := by
      simpa only [Nat.cast_zero] using after_splice 0 n x y
    rw [exterior_mem hF hS,before_splice,a]
  rw [joint,Measure.map_apply (measurable_splice _)
    (slab_measurable ((F.part_meas hS).inter (word_measurable w)) z),eq,Measure.prod_prod]

theorem split_independent (hF : Cells.exterior n F) (hS : S ∈ F.parts)
    (w : Word A n) :
    (split p n).real (S ∩ wordEvent w) = (joint p.law n).real S * wordProb p w := by
  have a := F.part_meas hS
  have b := a.inter (word_measurable w)
  have e : split p n (S ∩ wordEvent w) = joint p.law n S * p.law (wordEvent w) := by
    rw [joint,split_eq,Measure.map_apply (measurable_splice n) b,
      Measure.map_apply (measurable_splice n) a,Measure.prod_apply_symm (measurable_splice n b),
      Measure.prod_apply_symm (measurable_splice n a),
      ←lintegral_mul_const _ (measurable_measure_prodMk_right (measurable_splice n a))]
    exact lintegral_congr fun z => split_slab p hF hS w z
  rw [wordProb,measureReal_def,e,ENNReal.toReal_mul,measureReal_def,measureReal_def]

end CutOverlaps
