import CutOverlaps.PrefixLayout

noncomputable section

/-! Uniformly enumerate words of each length, extending
them to two-sided paths only to use a common value type.
The index law is the actual stationary word distribution. -/

open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Spell

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A} (hp : p.Positive)

def names (A : Type*) [Fintype A] (n : ℕ) := Fintype.equivFin (Word A n)

def index (i n : ℕ) (x : Path A) := names A n (block i n x)

omit [Nonempty A] in
theorem measurable (i n : ℕ) : Measurable (index (A := A) i n) :=
  (measurable_of_countable (names A n)).comp (measurable_block _ _)

def law (n : ℕ) : Law (Path A) where
  size := Fintype.card (Word A n)
  mass := p.law.map (index 0 n)
  prob := Measure.isProbabilityMeasure_map (measurable _ _).aemeasurable
  full j := by
    rw [Measure.map_apply (measurable _ _) (measurableSet_singleton _)]
    have eq : index (A := A) 0 n ⁻¹' {j} = wordEvent ((names A n).symm j) := by
      ext x
      change names A n (block 0 n x) = j ↔ block 0 n x = (names A n).symm j
      exact Equiv.apply_eq_iff_eq_symm_apply _
    rw [eq]
    exact ENNReal.toReal_pos_iff.mp (p.cylinder_pos hp _) |>.1
  value j := extend ((names A n).symm j)

theorem read (i n : ℕ) (x : Path A) :
    (law hp n).value (index i n x) = extend (block i n x) := by
  change extend ((names A n).symm (names A n (block i n x))) = _
  rw [Equiv.symm_apply_apply]

theorem same (i n : ℕ) : p.law.map (index i n) = (law hp n).mass := by
  have eq : index (A := A) i n = index 0 n ∘ shift i := by
    funext x
    unfold index
    simp only [Function.comp_apply]
    apply congrArg (names A n)
    funext j
    simp [block,shift,add_comm]
  rw [eq,←Measure.map_map (measurable _ _) (measurable_shift _),p.stationary]
  rfl

end CutOverlaps.Dictionary.Spell

/-! The finite tuple is an exact reading of the
entire prefix, with arbitrary dependence among all
coordinates. No positivity of joint tuples is needed. -/

open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A} (hp : p.Positive) {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S)

def laws (j : Fin m) := Spell.law hp (a.len j)

def read (x : Path A) : Samples (a.laws hp) :=
  fun j => Spell.index (a.pos j.val) (a.len j) x

theorem measurable : Measurable (a.read hp) :=
  measurable_pi_lambda _ fun j => Spell.measurable (a.pos j.val) (a.len j)

def joint := p.law.map (a.read hp)

instance : IsProbabilityMeasure (a.joint hp) :=
  Measure.isProbabilityMeasure_map (a.measurable hp).aemeasurable

theorem source : MeasurePreserving (a.read hp) p.law (a.joint hp) :=
  ⟨a.measurable hp,rfl⟩

theorem marginal : Predict.marginals (a.laws hp) (a.joint hp) := by
  intro j
  rw [joint,Measure.map_map (measurable_pi_apply j) (a.measurable hp)]
  exact Spell.same hp (a.pos j.val) (a.len j)

theorem value (j : Fin m) (x : Path A) :
    Rectangle.value (a.laws hp) j (a.read hp x) = extend (a.part j x) :=
  Spell.read hp (a.pos j.val) (a.len j) x

theorem tested_value {i : ℕ} (hi : i ∈ S) (x : Path A) :
    block 0 n (Rectangle.value (a.laws hp) (a.pick i) (a.read hp x)) = block i n x := by
  rw [a.value,part,a.atTest i hi,a.tested i hi,read_extend]

theorem exactRead (x y : Path A) :
    a.read hp x = a.read hp y ↔ block 0 N x = block 0 N y := by
  rw [←a.complete]
  refine ⟨fun e j => ?_,fun e => funext fun j => ?_⟩
  · exact (Spell.names A (a.len j)).injective (congrFun e j)
  exact congrArg (Spell.names A (a.len j)) (e j)

end CutOverlaps.Dictionary.Layout
