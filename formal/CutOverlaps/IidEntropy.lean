import CutOverlaps.IidSpelling
import CutOverlaps.PastTariff

/-! Group all spellings of an interval map before taking its entropy.
The finite index set consists of functions from the closed interval,
with no choice of extension and no representative multiplicities. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Line.Iid
open Components TestGeometry

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] {n : ℕ}

variable [Nonempty A] (f : A → ℝ → ℝ)

def label (w : Word A n) (x : segment) : ℝ := product f w x

def products (n : ℕ) : Finset (segment → ℝ) :=
  Finset.univ.image (label (n := n) f)

def mass (n : ℕ) (P : segment → ℝ) : ℝ :=
  ∑ w : Word A n with label f w = P, weight ν w

def shannon (n : ℕ) : ℝ :=
  ∑ P ∈ products f n, mass ν f n P * bits (mass ν f n P)

theorem probability_product (x : Path A) :
    (independent ν).real ((originalLabel f segment n).atPoint x) =
      mass ν f n (label f (block 0 n x)) := by
  let T := Finset.univ.filter (fun w : Word A n => label f w = label f (block 0 n x))
  have e : (originalLabel f segment n).atPoint x = {y | block 0 n y ∈ T} := by
    ext y
    change label f (block 0 n y) = label f (block 0 n x) ↔ block 0 n y ∈ T
    simp [T]
  rw [e]
  change (bernoulli ν).law.real {y | block 0 n y ∈ T} = _
  rw [← Dictionary.Past.mass_words]
  exact Finset.sum_congr rfl fun w _ => probability ν w

theorem entropy (n : ℕ) :
    entropyOf (bernoulli ν) (originalLabel f segment n) = shannon ν f n := by
  let g (w : Word A n) := bits (mass ν f n (label f w))
  have score : Cells.score (bernoulli ν).law univ (originalLabel f segment n)
      (Cells.trivialCells A) = fun x => g (block 0 n x) := by
    funext x
    rw [one_score]
    exact congrArg bits (probability_product ν f x)
  rw [entropyOf,Cells.entropy,score,Measure.restrict_univ]
  change (∫ w, g (block 0 n w) ∂independent ν) = _
  rw [average]
  have mem : ∀ w ∈ (Finset.univ : Finset (Word A n)), label f w ∈ products f n :=
    fun _ hw => Finset.mem_image_of_mem _ hw
  rw [← Finset.sum_fiberwise_of_maps_to mem (fun w => weight ν w * g w),shannon]
  refine Finset.sum_congr rfl fun P _ => ?_
  unfold mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  unfold g
  rw [(Finset.mem_filter.mp hw).2]
  rfl

end CutOverlaps.Line.Iid
