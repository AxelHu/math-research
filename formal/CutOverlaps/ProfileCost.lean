import CutOverlaps.ContractionLists

/-! A nonasymptotic profile inequality. The exceptional event
may depend on L and the full process. The estimate is uniform
in the initial grid level. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Cells Components Observation Angles

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X]
    [Fintype K] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} (s : Presentation f K)
    {n L : ℕ} {B : Set (Path A)} (p : Process A)

def listCost (K : Type*) [Fintype K] := bits (1/(boxes K 1:ℝ)) + 1

theorem output_price (mB : MeasurableSet B) (quick : ∀ x ∈ B, s.fast n L x) (u : ℕ) :
    entropy p.law univ (s.coding.cell 0 (u+L)) (s.rows n u) ≤
      listCost K + p.law.real Bᶜ * (Fintype.card K*((L:ℝ)+3)) := by
  have near := (s.narrow_list p mB quick u).trans
    (mul_le_of_le_one_left (Grid.list_price_nonneg (by unfold boxes; positivity))
      ((measureReal_mono (μ := p.law) (subset_univ B)).trans_eq probReal_univ))
  have far := ((s.wide_list n u L).price p.law (by unfold boxes; positivity) mB.compl).trans
    (mul_le_mul_of_nonneg_left (full_price K L) measureReal_nonneg)
  let X := s.coding.cell 0 (u+L)
  let Y := s.rows n u
  have reveal := Cells.reveal p.law mB X Y (Y.pair X) (Y.fst X) (Y.snd X)
  have binary := binary_bound p.law _ Y (flag_size mB)
  rw [probReal_univ] at binary
  have nn := entropy_nonneg p.law MeasurableSet.univ (flag B mB) (Y.pair X)
  unfold listCost
  dsimp only [X,Y] at reveal binary nn
  linarith only [near,far,reveal,binary,nn]

variable [MeasurableSpace X] [BorelSpace X]

theorem profile_cost (meas : Measurable s.point) (mB : MeasurableSet B)
    (quick : ∀ x ∈ B, s.fast n L x) (u : ℕ) :
    entropyOf p (s.coding.cell 0 (u+L)) - entropyOf p (s.coding.cell 0 u) ≤
      (s.observed meas).pointInfo p n +
        (listCost K + p.law.real Bᶜ * (Fintype.card K*((L:ℝ)+3))) :=
  (s.window meas p n u L).trans (add_le_add le_rfl (s.output_price p mB quick u))

end CutOverlaps.Phase.Presentation
