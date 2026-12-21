import CutOverlaps.FineHistory
import CutOverlaps.CheapHistory
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! The two information rates from finite histories. The fine
comparison does not require approximating these infima at each
step. Only the coarse comparison needs one near-minimizer. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells

variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [MeasurableSpace X] (p : Process A) (Y : Observation (Path A) X)

def ordinaryCost (i : ℕ) := entropy p.law univ (words A 1) (Grid.past A i)

def observedCost (i : ℕ) := Y.cost p.law (words A 1) (Grid.past A i)

def sourceRate := ⨅ i, ordinaryCost p i

def hiddenRate := ⨅ i, observedCost p Y i

theorem ordinary_below : BddBelow (range (ordinaryCost p)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact entropy_nonneg p.law MeasurableSet.univ _ _

theorem observed_below : BddBelow (range (observedCost p Y)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact Y.cost_nonneg _ _ _

theorem source_limit : Tendsto (ordinaryCost p) atTop (𝓝 (sourceRate p)) := by
  apply tendsto_atTop_ciInf _ (ordinary_below p)
  intro i j le
  exact entropy_mono p.law MeasurableSet.univ _ (Grid.past_refines le)

theorem hidden_limit : Tendsto (observedCost p Y) atTop (𝓝 (hiddenRate p Y)) := by
  apply tendsto_atTop_ciInf _ (observed_below p Y)
  intro i j le
  apply Y.le_cost
  intro R
  refine (Y.cost_le p.law (words A 1) (Grid.past A j) R).trans ?_
  exact entropy_mono p.law MeasurableSet.univ _
    ((((Grid.past A j).fst (Y.read R)).trans (Grid.past_refines le)).pair (snd _ _))

theorem observed_price (n : ℕ) :
    (Y.moved n).cost p.law (words A (n+1)) (words A n) = observedCost p Y n := by
  unfold observedCost Observation.cost
  congr 2
  funext R
  unfold Observation.given
  rw [←pull_entropy (shift_preserving p n) (words A 1)]
  have eq : ((Grid.past A n).pair (Y.read R)).pull (shift n) (measurable_shift _) =
      (words A n).pair ((Y.moved n).read R) := by
    refine Cells.ext fun x => ?_
    change (Grid.moved (Grid.past A n) n).atPoint x ∩ ((Y.moved n).read R).atPoint x = _
    rw [Chunk.at_start]
    rfl
  rw [eq,Chunk.join_words]
  let Q := (words A n).pair ((Y.moved n).read R)
  have e : Q.pair ((words A n).pair (Grid.moved (words A 1) n)) =
      Q.pair (Grid.moved (words A 1) n) := by
    apply Cells.ext
    intro x
    exact subset_antisymm (fun _ h => ⟨h.1,h.2.2⟩) (fun _ h => ⟨h.1,h.1.1,h.2⟩)
  change entropy _ _ _ Q = entropy _ _ (Grid.moved (words A 1) n) Q
  simp only [entropy,score,e]

theorem ordinary_step (n : ℕ) :
    entropyOf p (words A (n+1)) = entropyOf p (words A n) + ordinaryCost p n := by
  rw [entropyOf,Chunk.join_words,slice_chain _ MeasurableSet.univ,pair_trivial,ordinaryCost,
    ←pull_entropy (shift_preserving p n) (words A 1)]
  change _ = _ + entropy _ _ (Grid.moved (words A 1) n) (Grid.moved (Grid.past A n) n)
  rw [Chunk.at_start]
  rfl

end CutOverlaps.Information
