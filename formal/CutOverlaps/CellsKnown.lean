import CutOverlaps.CappedInformation

/-! Real-valued functions determined by a finite partition.
All atoms, including those of mass zero, are allowed. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Cells Ω} {f g : Ω → ℝ}

def Known (P : Cells Ω) (f : Ω → ℝ) :=
  ∀ x y, y ∈ P.atPoint x → f y = f x

theorem Known.mono (h : P.Known f) (r : Q.refines P) : Q.Known f :=
  fun x y hy => h x y (r x hy)

theorem Known.measurable (h : P.Known f) : Measurable f := by
  intro E _
  apply Angles.cells_measurable P
  intro x hx y hy
  change f y ∈ E
  rw [h x y hy]
  exact hx

theorem Known.integrable (h : P.Known f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ := by
  let F : Set Ω → ℝ := fun U => if hu : U.Nonempty then f hu.choose else 0
  have eq : f = fun x => F (P.atPoint x) := by
    funext x
    have hx : (P.atPoint x).Nonempty := ⟨x,P.mem x⟩
    rw [show F (P.atPoint x) = f hx.choose from dif_pos hx]
    exact (h _ _ hx.choose_spec).symm
  rw [eq]
  exact P.integrable μ F

theorem Known.const (P : Cells Ω) (c : ℝ) : P.Known (fun _ => c) :=
  fun _ _ _ => rfl

theorem Known.mul (hf : P.Known f) (hg : P.Known g) : P.Known (fun x => f x * g x) :=
  fun x y hy => congrArg₂ (· * ·) (hf x y hy) (hg x y hy)

theorem Known.sub (hf : P.Known f) (hg : P.Known g) : P.Known (fun x => f x - g x) :=
  fun x y hy => congrArg₂ (· - ·) (hf x y hy) (hg x y hy)

theorem Known.comp (hf : P.Known f) (u : ℝ → ℝ) : P.Known (fun x => u (f x)) :=
  fun x y hy => congrArg u (hf x y hy)

theorem Known.score (μ : Measure Ω) (P Q : Cells Ω) :
    (Q.pair P).Known (Cells.score μ univ P Q) := by
  intro x y hy
  simp only [Cells.score,pointCost,(Q.pair P).stable hy,Q.stable hy.1]

end CutOverlaps.Cells
