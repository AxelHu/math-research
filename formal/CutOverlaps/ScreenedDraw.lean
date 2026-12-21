import CutOverlaps.ReadableFlag
import CutOverlaps.ProposalLaw

/-! The same angle flag works for all W,H, all proposals and every
test scale inside a screened experiment. Its probability estimate
uses the entropy of the actual G distribution. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Grid Avoid

variable {A : Type*} [MeasurableSpace A] {b m l k : ℕ}
    {p : Process A} {c : ℕ → ℤ} {S : Set (Path A)} {β : ℝ}

structure Draw (p : Process A) (c : ℕ → ℤ) (k : ℕ) (S : Set (Path A))
    (m l : ℕ) (β : ℝ) where
  first : FirstCut c m (k+1)
  last : c k = ((m+l:ℕ):ℤ)
  screened : Screening m l S
  measurable : MeasurableSet S
  mass : 0 < (p.reference c (k+1)).real S
  nonneg : 0 ≤ β
  screen : Screen (angleLaw p c k S m l) (Path A) β
  compare : ∀ g u, MeasurableSet {y | u ∈ (screen.angle y).atPoint g}
  future : ∀ x y : Path A, (∀ i, 0 ≤ i → x i = y i) → screen.angle x = screen.angle y

structure Children (p : Process A) (l : ℕ) (β : ℝ) where
  fine : Word A l → Cells (Path A)
  coarse : Word A l → Cells (Path A)
  t : ℝ
  positive : 0 < t
  bound : ∀ g, Cells.entropy p.law univ (fine g) (coarse g) ≤ (1-2*β)*t

def Children.inputs (e : Children p l β) (g : Word A l) :=
  heavy p.law (e.fine g) (e.coarse g) e.t

namespace Draw

variable (s : Draw p c k S m l β)

def flag (b : ℕ) := read b m l ⁻¹' s.screen.mark

theorem after (b : ℕ) : later 0 (s.flag b) :=
  later_read b m (s.screen.later s.future)

include s in
theorem probability : IsProbabilityMeasure (angleLaw p c k S m l) :=
  angle_probability p s.last s.measurable s.screened s.mass

variable [Fintype A] [MeasurableSingletonClass A]

theorem mark_measurable : MeasurableSet s.screen.mark :=
  s.screen.measurable s.compare

theorem flag_measurable (b : ℕ) : MeasurableSet (s.flag b) :=
  measurable_read _ _ _ s.mark_measurable

variable [Nonempty A]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem pulls (u : Word A b) (H : Word A m) :
    frame u H ⁻¹' s.flag b = s.screen.mark :=
  frame_mark u H (s.screen.later s.future)

end Draw
end CutOverlaps.Angles
