import CutOverlaps.PointChain
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Exact recovery of an observation after a finite label is
known. For a finite family of embeddings both directions hold. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Observation
open Cells

variable {Ω X B : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {Q : Cells Ω} {Y Z : Observation Ω X}

theorem common_reading (f : B → Cells X) (s : Finset B) :
    ∃ R : Cells X, ∀ i ∈ s, R.refines (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨blank X,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨R,all⟩ := ih
    refine ⟨R.pair (f i),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hit
    · exact R.snd _
    exact (R.fst _).trans (all j hit)

variable [Fintype B]

theorem read_branch (b : Ω → B) (seen : ∀ x y, y ∈ Q.atPoint x → b y = b x)
    (f : B → X → X) (meas : ∀ i, Measurable (f i))
    (recover : ∀ x, Y.value x = f (b x) (Z.value x)) (R : Cells X) :
    ∃ S : Cells X, (Q.pair (Z.read S)).refines (Q.pair (Y.read R)) := by
  obtain ⟨S,common⟩ := common_reading (fun i => R.read (meas i)) Finset.univ
  refine ⟨S,?_⟩
  intro x y hit
  refine ⟨hit.1,?_⟩
  change Y.value y ∈ R.atPoint (Y.value x)
  rw [recover y,recover x,seen x y hit.1]
  exact common (b x) (Finset.mem_univ _) (Z.value x) hit.2

theorem branch_cost (μ : Measure Ω) [IsFiniteMeasure μ] (P : Cells Ω)
    (b : Ω → B) (seen : ∀ x y, y ∈ Q.atPoint x → b y = b x)
    (f : B → X → X) (meas : ∀ i, Measurable (f i))
    (recover : ∀ x, Y.value x = f (b x) (Z.value x)) :
    Z.cost μ P Q ≤ Y.cost μ P Q := by
  apply Y.le_cost
  intro R
  obtain ⟨S,h⟩ := read_branch b seen f meas recover R
  exact (Z.cost_le μ P Q S).trans (entropy_mono μ MeasurableSet.univ P h)

theorem branch_eq (μ : Measure Ω) [IsFiniteMeasure μ] (P : Cells Ω)
    (b : Ω → B) (seen : ∀ x y, y ∈ Q.atPoint x → b y = b x)
    (f : B → X → X) (emb : ∀ i, MeasurableEmbedding (f i))
    (recover : ∀ x, Y.value x = f (b x) (Z.value x)) :
    Y.cost μ P Q = Z.cost μ P Q := by
  apply le_antisymm _ (branch_cost μ P b seen f (fun i => (emb i).measurable) recover)
  refine branch_cost μ P b seen (fun i => Function.extend (f i) id id)
    (fun i => (emb i).measurable_extend measurable_id measurable_id) ?_
  intro x
  simp only [recover,(emb (b x)).injective.extend_apply,id_eq]

end CutOverlaps.Observation
