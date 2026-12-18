import ConditionalPowers.Offsets
import Mathlib.Tactic

/-! A retained tuple has a common residue class with sufficiently
many good block starts. All choices are made after the terminal tuple
is fixed; the union bound over offsets is a separate argument. -/
noncomputable section
namespace ConditionalPowers.FavorableResidue
open Finset
variable {I T R : Type*} [Fintype I] [Fintype T] [Fintype R] [Nonempty I] [Nonempty R] [DecidableEq R]

theorem favorable_residue (bad : I→T→ℝ)
    (hBad : ∀ i t,0≤bad i t) {γ : ℝ} (hΓ : ∀ i,∑ t,bad i t≤γ*Fintype.card T)
    (offset : T→R) :
    ∃ r : R, (1-2*γ)*Fintype.card T/(Fintype.card R:ℝ) ≤
      ∑ t with offset t=r, if 2*(∑ i,bad i t)≤(Fintype.card I:ℝ) then 1 else 0 := by
  classical
  let g (t : T) : ℝ := if 2*(∑ i,bad i t)≤(Fintype.card I:ℝ) then 1 else 0
  have H := ConditionalPowers.many_starts bad hBad hΓ
  obtain ⟨r,hr⟩ := ConditionalPowers.good_offset offset g
  have hR : 0<(Fintype.card R:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card R)
  exact ⟨r,(div_le_iff₀ hR).mpr (by simpa only [mul_comm] using H.trans hr)⟩

omit [Fintype T] in
theorem one_final_node_cost [DecidableEq T] (g : T→ℝ) (G : Finset T) (t : T) (ht : t∈G)
    (hg : g t≤1) :
    (∑ j∈G,g j)-1≤∑ j∈G.erase t,g j := by
  have H := Finset.sum_erase_add _ g ht
  linarith

end ConditionalPowers.FavorableResidue

#print axioms ConditionalPowers.FavorableResidue.favorable_residue
#print axioms ConditionalPowers.FavorableResidue.one_final_node_cost
