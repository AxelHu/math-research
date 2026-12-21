import CutOverlaps.ScreenedDraw
import CutOverlaps.GridCoding

/-! The ordinary dyadic profile gives the entropy hypothesis
for every choice of the starting level, including levels chosen
from the sampled G spelling. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Angles
open Cells Phase

variable {A I : Type*} [MeasurableSpace A] [Fintype I]
    {p : Process A} {d : Coding A I} {l L : ℕ} {t β : ℝ}

theorem difference (p : Process A) {X Y : Cells (Path A)} (h : X.refines Y) :
    entropy p.law univ X Y = entropyOf p X - entropyOf p Y := by
  rw [entropyOf,entropyOf,entropy,entropy,entropy,
    ←integral_sub (score_integrable _ _ _ _).integrableOn
      (score_integrable _ _ _ _).integrableOn]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [one_score,one_score]
  simp only [score,pointCost,pair,univ_inter,inter_eq_self_of_subset_right (h x)]

theorem grid_cost (p : Process A) (d : Coding A I) (u L : ℕ) :
    entropy p.law univ (d.cell 0 (u+L)) (d.cell 0 u) =
      entropyOf p (d.cell 0 (u+L)) - entropyOf p (d.cell 0 u) := by
  apply difference
  intro x y h
  exact d.cell_iff.mpr fun i => nested (Nat.le_add_right _ _) (d.cell_iff.mp h i)

def Profile (p : Process A) (d : Coding A I) (L : ℕ) (t β : ℝ) : Prop :=
  ∀ u : ℕ, entropyOf p (d.cell 0 (u+L)) - entropyOf p (d.cell 0 u) ≤ (1-2*β)*t

def Profile.children (profile : Profile p d L t β) (pos : 0 < t)
    (level : Word A l → ℕ) : Children p l β where
  fine g := d.cell 0 (level g + L)
  coarse g := d.cell 0 (level g)
  t := t
  positive := pos
  bound g := (grid_cost p d (level g) L).trans_le (profile (level g))

end CutOverlaps.Angles
