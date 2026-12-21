import CutOverlaps.MeasureComparison
import CutOverlaps.Coordinates

/-! Pulling finite reports from the word process to an experiment
with extra random variables. To transfer a conditional entropy of
two word reports it suffices to compare the word probabilities. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {π : Ω → Ω'} (hπ : Measurable π)

def read (P : Cells Ω') (hπ : Measurable π) : Cells Ω where
  atPoint x := π ⁻¹' P.atPoint (π x)
  mem x := P.mem (π x)
  stable := fun x y h => by rw [P.stable (show π y ∈ P.atPoint (π x) from h)]
  meas x := (P.meas _).preimage hπ
  finite := (P.finite.image (fun U => π ⁻¹' U)).subset
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,mem_range_self (π x),rfl⟩)

theorem read_refines {P Q : Cells Ω'} (h : P.refines Q) :
    (P.read hπ).refines (Q.read hπ) := fun x _ hxy => h (π x) hxy

theorem read_score (μ : Measure Ω) (P Q : Cells Ω') (x : Ω) :
    score μ univ (P.read hπ) (Q.read hπ) x = score (μ.map π) univ P Q (π x) := by
  simp only [score,pointCost,univ_inter,measureReal_def]
  rw [Measure.map_apply hπ ((Q.pair P).meas _),Measure.map_apply hπ (Q.meas _)]
  rfl

theorem read_entropy (μ : Measure Ω) [IsFiniteMeasure μ] (P Q : Cells Ω') :
    entropy μ univ (P.read hπ) (Q.read hπ) = entropy (μ.map π) univ P Q := by
  simp only [entropy,setIntegral_univ,read_score hπ]
  rw [integral_map hπ.aemeasurable (score_integrable (μ.map π) univ P Q).aestronglyMeasurable]

variable {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ}
    {W P Q : Cells Ω}

theorem word_comparison (hc : 0 ≤ C)
    (dom : ∀ x, μ.real (W.atPoint x) ≤ C * ν.real (W.atPoint x))
    (wp : W.refines P) (wq : W.refines Q) :
    entropy μ univ P Q ≤ C * entropy ν univ P Q := by
  refine local_comparison P Q hc ?_
  intro U hU V hV
  have meas := (Q.part_meas hU).inter (P.part_meas hV)
  rw [←W.mass_sum μ meas,←W.mass_sum ν meas,Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  rcases ((U ∩ V) ∩ T).eq_empty_or_nonempty with z|⟨x,hx⟩
  · rw [z]
    simp
  have q := wq x
  have p := wp x
  rw [Q.eq_of_mem hU hx.1.1] at q
  rw [P.eq_of_mem hV hx.1.2] at p
  rw [←W.eq_of_mem hT hx.2,inter_eq_right.mpr (subset_inter q p)]
  exact dom x

end CutOverlaps.Cells
