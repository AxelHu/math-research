import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# The third lower-central term of a split extension

The exceptional component quotient in the four-question reduction
has a section. The subgroup argument does not require freeness, nor
normality of the chosen complement.
-/

namespace KleinCorrelations

open scoped commutatorElement
open Subgroup

variable {G : Type*} [Group G]

/-- Third lower-central term of a subgroup, in its ambient group. -/
def third (A : Subgroup G) : Subgroup G := ⁅⁅A, A⁆, A⁆

lemma third_le (A : Subgroup G) : third A ≤ A :=
  (commutator_mono (commutator_le_self A) le_rfl).trans (commutator_le_self A)

/-- Collect a normal factor in a commutator, keeping the other
factor as a subgroup rather than replacing it by its normal closure. -/
lemma collect {A B N P D : Subgroup G} [N.Normal] [hd : D.Normal]
    (ha : A ≤ N ⊔ P) (hc : ⁅N, B⁆ ≤ D) : ⁅A, B⁆ ≤ D ⊔ ⁅P, B⁆ := by
  apply commutator_le.mpr
  intro x hx b hb
  have h : x ∈ P ⊔ N := by rw [sup_comm]; exact ha hx
  obtain ⟨p, hp, n, hn, rfl⟩ := mem_sup_of_normal_right.mp h
  apply mem_sup_of_normal_left.mpr
  refine ⟨p * ⁅n, b⁆ * p⁻¹, hd.conj_mem _ (hc (commutator_mem_commutator hn hb)) p,
    ⁅p, b⁆, commutator_mem_commutator hp hb, ?_⟩
  simp only [commutatorElement_def]
  group

/-- Three subgroups modulo a normal subgroup. -/
lemma rotate {A B C D : Subgroup G} [D.Normal]
    (hb : ⁅⁅B, C⁆, A⁆ ≤ D) (hc : ⁅⁅C, A⁆, B⁆ ≤ D) : ⁅⁅A, B⁆, C⁆ ≤ D := by
  have zero (T : Subgroup G) : T ≤ D ↔ T.map (QuotientGroup.mk' D) = ⊥ := by
    rw [map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [zero, map_commutator, map_commutator] at hb hc ⊢
  exact commutator_commutator_eq_bot_of_rotate hb hc

variable {N P : Subgroup G} [N.Normal]

lemma collect_derived (join : N ⊔ P = ⊤) :
    ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ ⁅N, (⊤ : Subgroup G)⁆ ⊔ ⁅P, P⁆ := by
  refine (collect join.ge le_rfl).trans (sup_le le_sup_left ?_)
  rw [commutator_comm P]
  exact collect join.ge (commutator_mono le_rfl le_top)

lemma collect_third (join : N ⊔ P = ⊤) :
    third (⊤ : Subgroup G) ≤ ⁅⁅N, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ ⊔ third P := by
  have h : ⁅N, ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆ ≤ ⁅⁅N, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ := by
    rw [commutator_comm N]
    exact rotate (by rw [commutator_comm _ N]) le_rfl
  unfold third
  rw [commutator_comm _ ⊤]
  refine (collect join.ge h).trans (sup_le le_sup_left ?_)
  rw [commutator_comm P]
  exact collect (collect_derived join) (commutator_mono le_rfl le_top)

/-- The quotient admits a section with image P. -/
theorem split_third (join : N ⊔ P = ⊤) (meet : N ⊓ P = ⊥) :
    N ⊓ third (⊤ : Subgroup G) = ⁅⁅N, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ := by
  have hn : ⁅⁅N, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ ≤ N :=
    (commutator_le_left _ _).trans (commutator_le_left _ _)
  refine le_antisymm ?_ (le_inf hn (commutator_mono (commutator_mono le_top le_rfl) le_rfl))
  intro x hx
  obtain ⟨hx, hx'⟩ := mem_inf.mp hx
  obtain ⟨d, hd, p, hp, rfl⟩ := mem_sup_of_normal_left.mp (collect_third join hx')
  have hpn : p ∈ N := (N.mul_mem_cancel_left (hn hd)).mp hx
  have hp1 : p ∈ N ⊓ P := ⟨hpn, third_le P hp⟩
  rw [meet, mem_bot] at hp1
  rwa [hp1, mul_one]

end KleinCorrelations
