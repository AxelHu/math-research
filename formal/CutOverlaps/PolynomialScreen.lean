import CutOverlaps.AngleBudget

/-! The high-entropy and cardinality bounds for each derivative
partition suffice to construct the flag. The label and the cells
are independent of the probability estimate on the flag. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Components Grid Avoid

variable {A : Type*} [MeasurableSpace A] {k m l r L N : ℕ}
    {p : Process A} {c : ℕ → ℤ} {S : Set (Path A)}
    {D d₀ E C : ℝ} {e : Exponents D d₀}

structure DerivativeDraw (p : Process A) (c : ℕ → ℤ) (k : ℕ) (S : Set (Path A))
    (m l : ℕ) (e : Exponents D d₀) (C : ℝ) (r L : ℕ) where
  first : FirstCut c m (k+1)
  last : c k = ((m+l:ℕ):ℤ)
  screened : Screening m l S
  label : Cells (Word A l)
  angle : Path A → Cells (Word A l)
  compare : ∀ g u, MeasurableSet {y | u ∈ (angle y).atPoint g}
  future : ∀ x y : Path A, (∀ i, 0 ≤ i → x i = y i) → angle x = angle y
  size : ∀ y, (angle y).parts.card * tolerance (d₀*L) ≤ C * (L:ℝ)^r
  entropy : ∀ y, (d₀-e.δ)*L ≤ Cells.entropy (angleLaw p c k S m l) univ (angle y) label

def DerivativeDraw.draw (w : DerivativeDraw p c k S m l e C r L)
    (meas : MeasurableSet S) (mass : 0 < (p.reference c (k+1)).real S)
    (budget : Budget e E C r L N) : Draw p c k S m l e.β where
  first := w.first
  last := w.last
  screened := w.screened
  measurable := meas
  mass := mass
  nonneg := e.hit.le
  screen := {
    label := w.label
    angle := w.angle
    t := e.a*L
    cap := (d₀+e.δ)*L
    gap := mul_lt_mul_of_pos_right (e.below.trans (lt_add_of_pos_right _ e.loss))
      (Nat.cast_pos.mpr budget.positive)
    count := fun y => budget.count _ (w.size y)
    information := fun y => (e.angle_budget _ budget.large).trans (w.entropy y)
  }
  compare := w.compare
  future := w.future

end CutOverlaps.Angles
