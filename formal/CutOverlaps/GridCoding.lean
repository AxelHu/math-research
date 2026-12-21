import CutOverlaps.GridDigit
import CutOverlaps.LetterProfile

/-! A bounded measurable coding by real coordinates gives a
nested family of finite grid readings at any fixed translate. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase

structure Coding (A I : Type*) [MeasurableSpace A] where
  value : Path A → I → ℝ
  measurable : ∀ i, Measurable (fun x => value x i)
  bound : ℝ
  bounded : ∀ x i, |value x i| ≤ bound
  future : ∀ x y, (∀ j, 0 ≤ j → x j = y j) → value x = value y

namespace Coding

variable {A I : Type*} [MeasurableSpace A] (g : Coding A I)

def label (θ : ℝ) (k : ℕ) (x : Path A) := fun i => digit k θ (g.value x i)

theorem label_measurable (θ : ℝ) (k : ℕ) : Measurable (g.label θ k) := by
  refine measurable_pi_lambda _ fun i => ?_
  exact (((g.measurable i).add_const θ).div_const (period k)).floor

variable [Fintype I]

theorem labels (θ : ℝ) (k : ℕ) : (range (g.label θ k)).Finite := by
  let R := Icc (digit k θ (-g.bound)) (digit k θ g.bound)
  have f : {u : I → ℤ | ∀ i, u i ∈ R}.Finite :=
    Set.Finite.pi' (t := fun _ : I => R) (fun _ => finite_Icc _ _)
  refine f.subset ?_
  rintro _ ⟨x,rfl⟩
  intro i
  obtain ⟨l,u⟩ := abs_le.mp (g.bounded x i)
  exact ⟨digit_mono _ _ l,digit_mono _ _ u⟩

def cell (θ : ℝ) (k : ℕ) : Cells (Path A) :=
  Cells.byLabel (g.label θ k) (fun z => (g.label_measurable θ k)
    (measurableSet_singleton z)) (g.labels θ k)

theorem cell_iff {θ : ℝ} {k : ℕ} {x y : Path A} :
    y ∈ (g.cell θ k).atPoint x ↔ ∀ i, digit k θ (g.value y i) = digit k θ (g.value x i) := by
  change g.label θ k y = g.label θ k x ↔ _
  exact funext_iff

def scales (θ : ℝ) : Grid.Scales A where
  atLevel := g.cell θ
  nested := by
    intro i j h x y same
    exact (g.cell_iff).mpr fun l => Phase.nested h ((g.cell_iff).mp same l)
  future := by
    intro j x y z agree
    have eq := g.future y z (fun l h => agree l (by simpa only [Nat.cast_zero] using h))
    rw [g.cell_iff,g.cell_iff,eq]

theorem edge_measurable (k : ℕ) (θ r : ℝ) : MeasurableSet (edge g.value k θ r) :=
  measurable_edge g.measurable _ _ _

def Good (μ : Measure (Path A)) (θ : ℝ) :=
  ∀ n : ℕ, 2 ≤ n →
    μ.real (edge g.value (2^n) θ (radius (2^n))) ≤ (Fintype.card I:ℝ)/(↑((2:ℕ)^n):ℝ)

theorem phase (μ : Measure (Path A)) [IsProbabilityMeasure μ] : ∃ θ, g.Good μ θ :=
  fixed μ g.measurable

end Coding
end CutOverlaps.Phase
