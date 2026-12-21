import CutOverlaps.TracePoints

/-! The derivative experiment uses literal words evaluated
at the coded points. Every real experiment therefore serves
unchanged in the lifted model with the one-coordinate readout.
Only the comparison of the two norms needs a larger domain. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift.Aligned
open Components Angles Geometric TestGeometry

variable {A : Type*} [MeasurableSpace A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ} {r : Realized f I Unit} {q : Realized g J Unit}
    [Fintype A] [Nonempty A] (h : Aligned r q) {l : ℕ}

include h

theorem separation (y : Path A) (u v : Word A l) :
    dist (product g u (q.observation.point y)) (product g v (q.observation.point y)) =
    dist (product f u (r.observation.point y)) (product f v (r.observation.point y)) := by
  simp only [product,h.point,h.trace.words h.forward _ _ (r.coded y),
    Complex.isometry_ofReal.dist_eq]

theorem vectors (y : Path A) :
    (modulus ℂ).vector (l := l) q.observation y = (modulus ℝ).vector r.observation y := by
  funext G u
  change radial (Angles.slope g G (q.observation.point y)) = radial (Angles.slope f G (r.observation.point y))
  rw [radial,radial,Angles.slope,Angles.slope,h.point,h.derivative _ _ (r.coded y),Complex.norm_real]

variable [MeasurableSingletonClass A]

theorem derivative_cells (L : ℕ) (y : Path A) :
    (modulus ℂ).cells (l := l) q.observation L y = (modulus ℝ).cells r.observation L y := by
  rw [Readout.cells,Readout.cells,h.vectors]

omit [MeasurableSingletonClass A] in
theorem localization (P : Cells (Word A l)) (E : Set (Word A l)) (L : ℕ) :
    Together q.observation P E L ↔ Together r.observation P E L := by
  simp only [Together,h.separation]

theorem experiment (p : Process A) (ε κ : ℝ) (T k L : ℕ) :
    Nonempty (WordExperiment p q.observation (modulus ℂ) ε κ T k L) ↔
    Nonempty (WordExperiment p r.observation (modulus ℝ) ε κ T k L) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.l,e.width,e.pos,e.retained,e.mass,e.label,
      (h.localization _ _ _).mp e.together,?_⟩
    intro y
    rw [←h.derivative_cells]
    exact e.entropy y
  rintro ⟨e⟩
  refine ⟨e.l,e.width,e.pos,e.retained,e.mass,e.label,
    (h.localization _ _ _).mpr e.together,?_⟩
  intro y
  rw [h.derivative_cells]
  exact e.entropy y

theorem angles (p : Process A) :
    FiniteAngles p q.observation (modulus ℂ) ↔ FiniteAngles p r.observation (modulus ℝ) := by
  simp only [FiniteAngles,h.experiment]

end CutOverlaps.Lift.Aligned
