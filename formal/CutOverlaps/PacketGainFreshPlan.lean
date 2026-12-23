import CutOverlaps.PacketGainFreshNorm

/-! Pairwise tests for an actual family of products. Localization
is requested in unnormalized coordinates, only above a visible
threshold. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Probe Phase Decision

namespace Probe

variable {I : Type*} [Fintype I] {T : Set I} {lo hi N : ℕ}
    {C L b δ : ℝ} (D : Distortion.Data G.map Line.segment) (u : I → Piece G)


def readout (i : I) := (u i).wordFun

omit [Fintype I] in
theorem at_zero (i j : I) (p : Piece G) :
    dist ((u j).act 0) ((u i).act 0) = p.width *
      dist (coordinate (readout u) p.width i) (coordinate (readout u) p.width j) := by
  rw [← coord_gap _ _ _ p.width_pos]
  change dist ((u j).act 0) ((u i).act 0) =
    dist ((u j).wordFun ((0:unitInterval):ℝ)) ((u i).wordFun ((0:unitInterval):ℝ))
  rw [Piece.word_eq,Piece.word_eq]
  rfl

def plan (i₀ : I) (mem : i₀ ∈ T) (distortion : 2*D.maximum ≤ C)
    (near : ∀ i ∈ T, ∀ j ∈ T, ∀ z, dist ((u i).act z) ((u j).act z) ≤ δ)
    (small : 4*δ ≤ (u i₀).width)
    (narrow : δ ≤ (u i₀).width * period lo)
    (paid : (2*Fintype.card I)*C*b ≤ (u i₀).width * period hi * period N)
    (localize : ∀ i ∈ T, ∀ j ∈ T,
      (u i₀).width * mesh I hi ≤ dist ((u j).act 0) ((u i).act 0) →
      Localized (u j).wordFun (u i).wordFun L) :
    Products G.map T C L b lo hi N where
  maps := readout u
  spell i := (u i).spells
  norm := (u i₀).width
  positive := (u i₀).width_pos
  slope i hi _ hy := (u i).norm_common D (u i₀) distortion (near i hi i₀ mem) small hy
  narrow i hi j hj := by
    apply le_of_mul_le_mul_left _ (u i₀).width_pos
    rw [← at_zero]
    exact (near j hj i hi 0).trans narrow
  accuracy := paid
  localized i same j other gap := by
    apply localize i same j other
    rw [at_zero _ _ _ (u i₀)]
    exact mul_le_mul_of_nonneg_left gap (u i₀).width_pos.le

end Probe
end DistinctPressure.PacketGain
