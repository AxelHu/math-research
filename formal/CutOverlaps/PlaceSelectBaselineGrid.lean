import CutOverlaps.PlaceSelectBaselineAnchor

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack
open Cells DistinctPressure.PacketGain

variable (q : Pack A) variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

local notation "s" => Realized.observation (q.model p)
local notation "P" => Line.bernoulli q.ν

/-- The two coordinates are charged throughout the exceptional event,
even when the true support is real. -/
theorem anchor_read {j v : ℕ} {B : Set (Path q.R)}
    (big : (s).coding.bound < (2:ℝ)^j) (mB : MeasurableSet B)
    (Y : Cells (Path q.R)) (u : Path q.R → ℂ)
    (report : ∀ x y, y ∈ Y.atPoint x → dist (u x) (u y) ≤ period (v+1))
    (accurate : ∀ w ∈ B, dist (u w) ((s).point w : ℂ) ≤ period (v+1)/2) :
    entropyOf P ((s).coding.cell 0 v) ≤
      entropyOf P Y + 1 + Presentation.listCost Bool + q.paths.real Bᶜ * (2*((j:ℝ)+v+3)) := by
  let T := Y.pair (flag B mB)
  have short : (s).coding.shortOn B T 0 v := by
    intro x hx y hy a
    have good : y ∈ B := by simpa only [flag,hx,if_true] using hy.2
    rw [Coding.shift_zero,Coding.shift_zero]
    refine ((s).upper x y a).trans ?_
    rw [Subtype.dist_eq]
    have close := dist_triangle4 ((s).point x : ℂ) (u x) (u y) ((s).point y : ℂ)
    rw [dist_comm _ (u x)] at close
    linarith only [close,accurate x hx,accurate y good,report x y hy.1,Phase.finer v]
  have price := (s).coding.local_price P big mB short
  rw [Coding.moved_zero,Fintype.card_bool,Nat.cast_ofNat] at price
  have cost := Dictionary.Shared.joint (P).law ((s).coding.cell 0 v) T
  have pair := Dictionary.Shared.pair (P).law Y (flag B mB) (blank _)
  have bit := binary_bound (P).law _ (blank _) (flag_size mB)
  rw [probReal_univ] at bit
  have e : trivialCells q.R = blank _ := Cells.ext (fun z => (blank_at z).symm)
  rw [entropyOf,entropyOf,e]
  change entropy _ _ T _ ≤ _ at pair
  change _ ≤ _ + _ + _ + (P).law.real _ * _
  linarith only [cost,price,pair,bit]

end Pack

end CutOverlaps.History.Sets
