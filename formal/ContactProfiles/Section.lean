import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Compact sections and two contact profiles, with zero available by default. -/

noncomputable section
open Set Filter Topology

namespace ContactProfiles

/-- The point type is the section itself. The evaluation map sends a point
to a bounded linear functional on the normed space of perturbations. -/
structure Section (X E : Type*) [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  F : X → ℝ
  A : X → E →L[ℝ] ℝ
  nonneg : ∀ x, 0 ≤ F x
  continuous_F : Continuous F
  continuous_A : Continuous A

namespace Section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (S : Section X E)

/-- The perturbed function is nonnegative everywhere. -/
def Supports (p : E) : Prop := ∀ y, 0 ≤ S.F y + S.A y p

def Contact (x : X) (p : E) : Prop := S.Supports p ∧ S.F x + S.A x p = 0

/-- Positive and zero heights on a prescribed (possibly nonclosed) subset.
The default zero also covers empty feasible sets. -/
def heights (P : Set X) (t : ℝ) : Set ℝ :=
  insert 0 {a | ∃ x ∈ P, ∃ p : E, ‖p‖ ≤ t ∧ S.Contact x p ∧ S.F x = a}

def profile (P : Set X) (t : ℝ) : ℝ := sSup (S.heights P t)

def omega (t : ℝ) : ℝ := S.profile univ t

theorem continuous_eval (p : E) : Continuous fun x => S.A x p :=
  S.continuous_A.clm_apply continuous_const

theorem closed_supports : IsClosed {p | S.Supports p} := by
  have h : {p | S.Supports p} = ⋂ y, {p : E | 0 ≤ S.F y + S.A y p} := by
    ext p
    simp only [Supports, mem_setOf_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun y =>
    isClosed_le continuous_const (continuous_const.add (S.A y).continuous)

theorem closed_contacts : IsClosed {z : X × E | S.Contact z.1 z.2} :=
  (S.closed_supports.preimage continuous_snd).inter
    (isClosed_eq ((S.continuous_F.comp continuous_fst).add
      ((S.continuous_A.comp continuous_fst).clm_apply continuous_snd)) continuous_const)

theorem heights_mono {P Q : Set X} (hPQ : P ⊆ Q) {s t : ℝ} (hst : s ≤ t) :
    S.heights P s ⊆ S.heights Q t := by
  rintro _ (rfl | ⟨x, hx, p, hp, hc, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨x, hPQ hx, p, hp.trans hst, hc, rfl⟩

variable [CompactSpace X]

theorem heights_bounded (P : Set X) (t : ℝ) : BddAbove (S.heights P t) := by
  obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image S.continuous_F.continuousOn
  refine ⟨max 0 b, ?_⟩
  rintro _ (rfl | ⟨x, _, _, _, _, rfl⟩)
  · exact le_max_left _ _
  · exact (hb ⟨x, mem_univ _, rfl⟩).trans (le_max_right _ _)

theorem profile_nonneg (P : Set X) (t : ℝ) : 0 ≤ S.profile P t :=
  le_csSup (S.heights_bounded P t) (Or.inl rfl)

omit [CompactSpace X] in
theorem profile_le {P : Set X} {t b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ P, ∀ p : E, ‖p‖ ≤ t → S.Contact x p → S.F x ≤ b) :
    S.profile P t ≤ b := by
  refine csSup_le (s := S.heights P t) ⟨0, Or.inl rfl⟩ ?_
  rintro _ (rfl | ⟨x, hx, p, hp, hc, rfl⟩)
  · exact hb
  · exact h x hx p hp hc

theorem le_profile {P : Set X} {x : X} {p : E} {t : ℝ} (hx : x ∈ P)
    (hp : ‖p‖ ≤ t) (hc : S.Contact x p) : S.F x ≤ S.profile P t :=
  le_csSup (S.heights_bounded P t) (Or.inr ⟨x, hx, p, hp, hc, rfl⟩)

theorem profile_mono {P Q : Set X} (hPQ : P ⊆ Q) {s t : ℝ} (hst : s ≤ t) :
    S.profile P s ≤ S.profile Q t :=
  S.profile_le (S.profile_nonneg _ _) fun _ hx _ hp hc =>
    S.le_profile (hPQ hx) (hp.trans hst) hc

theorem profile_le_omega (P : Set X) (t : ℝ) : S.profile P t ≤ S.omega t :=
  S.profile_mono (subset_univ _) le_rfl

theorem omega_nonneg (t : ℝ) : 0 ≤ S.omega t := S.profile_nonneg _ _

theorem omega_mono : Monotone S.omega := fun _ _ h => S.profile_mono Subset.rfl h

theorem le_omega {x : X} {p : E} {t : ℝ} (hp : ‖p‖ ≤ t) (hc : S.Contact x p) :
    S.F x ≤ S.omega t :=
  S.le_profile (mem_univ _) hp hc

omit [CompactSpace X] in
theorem omega_le {t b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, ∀ p : E, ‖p‖ ≤ t → S.Contact x p → S.F x ≤ b) :
    S.omega t ≤ b :=
  S.profile_le hb fun x _ => h x

theorem omega_zero : S.omega 0 = 0 := by
  refine le_antisymm (S.omega_le le_rfl ?_) (S.omega_nonneg 0)
  intro x p hp hc
  have hp0 : p = 0 := norm_le_zero_iff.mp hp
  have h := hc.2
  rw [hp0, map_zero, add_zero] at h
  exact h.le

end Section
end ContactProfiles
