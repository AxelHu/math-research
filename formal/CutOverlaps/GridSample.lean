import CutOverlaps.EndRegular
import CutOverlaps.AddNoise
import CutOverlaps.TestSurvival

/-! Constructing the selected experiment from the endpoint tests.
The translate is appended after conditioning, and has exactly its
original law on every retained word and continuation. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}

structure Selection (e : Ends p ν ε η) (j : ι) (b N : ℕ) (β : ℝ) where
  m : ℕ
  G : Set (Path A)
  good : MeasurableSet G
  fixed : ∀ x ∈ G, (continuation A b m).atPoint x ⊆ G
  bad : (experiment p b (ν j)).real Gᶜ ≤ 1/4
  pos : 0 < β
  cap : β ≤ 1
  accuracy : ε ≤ β/16
  small : η ≤ 1/8
  size : b ≤ N
  nonzero : 1 ≤ N

namespace Selection

variable (a : Selection e j b N β)

abbrev H := continuation A b a.m

def T := trim (experiment p b (ν j)) (words A b) a.H
  (e.rejected j b N)ᶜ a.G (high p.law (experiment p b (ν j)) e.D) β

def sample := ProbabilityTheory.cond (experiment p b (ν j)) a.T

variable [Nonempty A] [∀ i, IsProbabilityMeasure (ν i)]

theorem regularity : Regular (experiment p b (ν j)) (words A b) a.H
    (e.rejected j b N)ᶜ a.G (high p.law (experiment p b (ν j)) e.D) β :=
  regular e j b N a.pos a.cap a.accuracy a.good a.fixed a.bad

theorem measurable : MeasurableSet a.T := a.regularity.trim_measurable

omit [Nonempty A] in
theorem matched (x : Path A) :
    p.law.real ((words A b).atPoint x) =
      (experiment p b (ν j)).real ((words A b).atPoint x) :=
  (experiment_mass p b (ν j) (block 0 b x)).symm

theorem mass : 1/4 ≤ (experiment p b (ν j)).real a.T :=
  a.regularity.mass (end_large e j a.small a.size a.nonzero) matched

instance prob : IsProbabilityMeasure a.sample :=
  conditioned_prob (lt_of_lt_of_le (by norm_num) a.mass)

theorem by_reference : Cells.Dominates (experiment p b (ν j)) a.sample 4 :=
  conditioned_reference a.measurable a.mass

theorem by_actual : Cells.Dominates p.law a.sample (4 * e.D) :=
  conditioned_actual (e.ac b j) (zero_lt_one.trans e.large).le a.measurable a.mass
    (fun _ h => h.2.2.2)

theorem retained (x : Path A) :
    (ProbabilityTheory.cond p.law (e.rejected j b N)ᶜ).real ((words A b).atPoint x) ≤
      4 * a.sample.real ((words A b).atPoint x) :=
  a.regularity.reverse (end_large e j a.small a.size a.nonzero) matched x

end Selection
end CutOverlaps.Grid
