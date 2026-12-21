import CutOverlaps.Conditional
import CutOverlaps.Refinements

/-! Finite partitions under a change of coordinates, and the
actual fine-given-coarse surprises read at any target position. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

namespace Cells

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Ω} {μ : Measure Ω}

def pull (P : Cells Ω) (f : Ω → Ω) (hf : Measurable f) : Cells Ω where
  atPoint x := f ⁻¹' P.atPoint (f x)
  mem x := P.mem (f x)
  stable := fun x y h => by rw [P.stable (show f y ∈ P.atPoint (f x) from h)]
  meas x := (P.meas _).preimage hf
  finite := (P.finite.image (fun U => f ⁻¹' U)).subset
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,mem_range_self (f x),rfl⟩)

theorem pull_cost (h : MeasurePreserving f μ μ) (P : Cells Ω) (x : Ω) :
    pointCost μ univ (P.pull f h.measurable) x = pointCost μ univ P (f x) := by
  rw [pointCost,pointCost,univ_inter,univ_inter,measureReal_def,measureReal_def]
  change bits (μ (f ⁻¹' P.atPoint (f x))).toReal = _
  rw [←Measure.map_apply h.measurable (P.meas _),h.map_eq]

theorem pull_score (h : MeasurePreserving f μ μ) (X Y : Cells Ω) (x : Ω) :
    score μ univ (X.pull f h.measurable) (Y.pull f h.measurable) x =
      score μ univ X Y (f x) := by
  exact congrArg₂ (· - ·) (pull_cost h (Y.pair X) x) (pull_cost h Y x)

theorem pull_entropy [IsFiniteMeasure μ] (h : MeasurePreserving f μ μ) (X Y : Cells Ω) :
    entropy μ univ (X.pull f h.measurable) (Y.pull f h.measurable) =
      entropy μ univ X Y := by
  simp only [entropy,setIntegral_univ,pull_score h]
  exact mean_preserved h (score_integrable μ univ X Y)

theorem ext {P Q : Cells Ω} (e : ∀ x, P.atPoint x = Q.atPoint x) : P = Q := by
  cases P
  cases Q
  congr
  exact funext e

end Cells

namespace Tower

open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {n : ℕ} {B : ℕ → Type*} (q : Tower A n B)

def reading (i : ℕ) : Cells (Path A) :=
  byLabel (fun x => q.label i (block 0 n x))
    (fun y => prefix_measurable (fun w => q.label i w = y))
    ((finite_range (q.label i)).subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self _))

def observe (i : ℕ) (j : ℤ) := (q.reading i).pull (shift j) (measurable_shift _)

theorem reading_refines (i : ℕ) : (q.reading (i+1)).refines (q.reading i) :=
  q.nested i

variable (p : Process A)

theorem reading_score (hp : p.Positive) (i : ℕ) (x : Path A) :
    score p.law univ (q.reading (i+1)) (q.reading i) x = q.increment p i x := by
  rw [q.difference p hp,score,pointCost,pointCost,univ_inter,univ_inter]
  change bits (p.law.real (q.event i x ∩ q.event (i+1) x)) - _ = _
  rw [inter_eq_right.mpr (q.nested i x)]
  rfl

theorem observed_score (hp : p.Positive) (i : ℕ) (j : ℤ) (x : Path A) :
    score p.law univ (q.observe (i+1) j) (q.observe i j) x =
      q.increment p i (shift j x) :=
  (pull_score (shift_preserving p j) _ _ x).trans (q.reading_score p hp i _)

end Tower
end CutOverlaps
