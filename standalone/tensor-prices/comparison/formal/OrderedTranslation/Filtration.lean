module

public import OrderedPhases.Layers

@[expose] public section

/-!
# Filtration indices for the lower central series

The level with paper index i is the library's (i-1)-st term, also
when i is zero.  We use the three-subgroups lemma after quotienting.
-/

namespace OrderedPhases.Calculus

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem rotate_le {A B C D : Subgroup G} [D.Normal]
    (h₁ : ⁅⁅B,C⁆,A⁆ ≤ D) (h₂ : ⁅⁅C,A⁆,B⁆ ≤ D) :
    ⁅⁅A,B⁆,C⁆ ≤ D := by
  let q := QuotientGroup.mk' D
  have eq (U : Subgroup G) : U ≤ D ↔ U.map q = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, show q.ker = D from QuotientGroup.ker_mk' D]
  rw [eq, Subgroup.map_commutator, Subgroup.map_commutator] at h₁ h₂ ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h₁ h₂

theorem lcs_bracket (i j : ℕ) :
    ⁅lowerCentralSeries G i, lowerCentralSeries G j⁆ ≤ lowerCentralSeries G (i+j+1) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add, central_step]
    exact le_rfl
  | succ i ih =>
    rw [central_step i]
    apply rotate_le
    · rw [Subgroup.commutator_comm, Nat.succ_add, central_step (i+j+1)]
      exact Subgroup.commutator_mono le_rfl (ih j)
    rw [Subgroup.commutator_comm _ ⊤, ← central_step, Subgroup.commutator_comm]
    convert ih (j+1) using 2
    omega

abbrev level (G : Type*) [Group G] (i : ℕ) := lowerCentralSeries G (i-1)

theorem level_mono {i j : ℕ} (h : i ≤ j) : level G j ≤ level G i :=
  lowerCentralSeries_antitone (Nat.sub_le_sub_right h 1)

theorem level_bracket (i j : ℕ) : ⁅level G i, level G j⁆ ≤ level G (i+j) :=
  (lcs_bracket _ _).trans (lowerCentralSeries_antitone (by omega))

theorem at_level {i j : ℕ} {x y : G} (hx : x ∈ level G i) (hy : y ∈ level G j) :
    ⁅x,y⁆ ∈ level G (i+j) :=
  level_bracket i j (Subgroup.commutator_mem_commutator hx hy)

end OrderedPhases.Calculus
