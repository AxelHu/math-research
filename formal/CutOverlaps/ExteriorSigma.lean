import CutOverlaps.Exterior
import MobiusOverlaps.Exterior

/-! Agreement off the target interval characterizes measurability
of finite reports with respect to the exterior sigma algebra.
The converse uses an explicit measurable section of the projection. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Cells

variable {A : Type*} [MeasurableSpace A] {n : ℕ}

def fill (a : A) (z : Exterior A 0 n) : Path A :=
  fun i => if h : i < 0 ∨ (0:ℤ)+n ≤ i then z ⟨i,h⟩ else a

theorem measurable_fill (a : A) : Measurable (fill (n := n) a) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i < 0 ∨ (0:ℤ)+n ≤ i
  · simp only [fill,dif_pos h]
    exact measurable_pi_apply _
  · simp only [fill,dif_neg h]
    exact measurable_const

omit [MeasurableSpace A] in
theorem filled_off (a : A) (n : ℕ) (x : Path A) :
    agreeOff n x (fill a (MobiusOverlaps.Cuts.outside 0 n x)) := by
  intro i h
  have e : i < 0 ∨ (0:ℤ)+n ≤ i := by simpa using h
  simp only [fill,dif_pos e,MobiusOverlaps.Cuts.outside]

theorem exterior_sigma (F : Cells (Path A)) :
    exterior n F ↔ ∀ x, MeasurableSet[exteriorSigma A 0 n] (F.atPoint x) := by
  constructor
  · intro h x
    let a := x 0
    refine ⟨fill a ⁻¹' F.atPoint x,(F.meas x).preimage (measurable_fill a),?_⟩
    ext y
    let z := fill a (MobiusOverlaps.Cuts.outside 0 n y)
    have e : F.atPoint z = F.atPoint y := F.stable (h _ _ (filled_off a n y))
    change z ∈ F.atPoint x ↔ y ∈ F.atPoint x
    constructor
    · intro hz
      rw [←F.stable hz,e]
      exact F.mem _
    · intro hy
      rw [←F.stable hy,←e]
      exact F.mem _
  · intro h x y he
    obtain ⟨U,_,e⟩ := h x
    have a : MobiusOverlaps.Cuts.outside 0 n y = MobiusOverlaps.Cuts.outside 0 n x := by
      funext i
      exact (he i.val (by simpa using i.property)).symm
    have u := F.mem x
    rw [←e,mem_preimage] at u ⊢
    rwa [a]

theorem outside_formula (p : Process A) (n : ℕ) (X C : Cells (Path A)) :
    Cells.outside p n X C = sInf {z : ℝ | ∃ F : Cells (Path A),
      (∀ x, MeasurableSet[exteriorSigma A 0 n] (F.atPoint x)) ∧
        z = entropy p.law univ X (C.pair F)} := by
  simp only [Cells.outside,possible,exterior_sigma]

end CutOverlaps.Cells
