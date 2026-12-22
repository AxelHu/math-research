import CutOverlaps.StopWindow
import MobiusOverlaps.Tail

/-! Count crossings at deterministic prefixes. A bounded relative
drop lets us sum first in the prefix length and charges at most
D levels at each length. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Step
open Continuations Phase

theorem crossings {φ : ℕ → ℝ} {β : ℝ} {m : ℕ} (U : Finset ℕ)
    (start : ∀ u ∈ U, β * period u < φ 0)
    (finish : ∀ u ∈ U, φ m ≤ β * period u) :
    (U.card : ℝ) ≤ ∑ j ∈ Finset.range m, ((levels φ β j U).card : ℝ) := by
  have h : U ⊆ (Finset.range m).biUnion (fun j => levels φ β j U) := by
    intro u hu
    obtain ⟨j,hm,_,hit⟩ := first_crossing (start u hu) (finish u hu)
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hm,
      Finset.mem_filter.mpr ⟨hu,hit⟩⟩
  exact_mod_cast (Finset.card_le_card h).trans Finset.card_biUnion_le

variable {A : Type*} [MeasurableSpace A] {𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {β κ η : ℝ} {a m D : ℕ} {p : Process A} {U : Finset ℕ}

def weight (p : Process A) (a : ℕ) (κ : ℝ) (g : A → 𝕜 → 𝕜) (Z : Set 𝕜)
    (β : ℝ) (U : Finset ℕ) (j : ℕ) (w : Path A) : ℝ :=
  if p.good a κ (block 0 (j+1) w) then ((levels (scale g Z w) β j U).card : ℝ)
  else 0

theorem weight_seen (j : ℕ) :
    Depends (j+1) (weight p a κ g Z β U j) := by
  intro w v e
  have eq : levels (scale g Z w) β j U = levels (scale g Z v) β j U := by
    refine Finset.filter_congr ?_
    intro u _
    have one := (scale_depends g Z j).longer (Nat.le_succ j) e
    have two := scale_depends g Z (j+1) e
    change scale g Z w j = scale g Z v j at one
    change scale g Z w (j+1) = scale g Z v (j+1) at two
    simp only [Cross,one,two]
  simp only [weight,e,eq]

theorem weight_bounds (slow : ∀ w : Path A, Drop (scale g Z w) D)
    (pos : 0 ≤ β) (j : ℕ) (w : Path A) :
    0 ≤ weight p a κ g Z β U j w ∧ weight p a κ g Z β U j w ≤ D := by
  unfold weight
  split
  · exact ⟨by positivity,Nat.cast_le.mpr (multiplicity (slow w) pos j U)⟩
  exact ⟨le_rfl,by positivity⟩

theorem weight_pos {j : ℕ} {w : Path A} (h : 0 < weight p a κ g Z β U j w) :
    p.good a κ (block 0 (j+1) w) ∧ ∃ u ∈ U, Cross (scale g Z w) β j u := by
  unfold weight at h
  split at h
  next good =>
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h)
    exact ⟨good,u,Finset.mem_filter.mp hu⟩
  exact (lt_irrefl _ h).elim

end CutOverlaps.Step
