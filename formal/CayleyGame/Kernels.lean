import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log

/-! # Joins of player kernels and their common filtration -/

namespace CayleyGame

open scoped commutatorElement

variable {I G : Type*} [Group G]

def derived (B : Subgroup G) : ℕ → Subgroup G
  | 0 => B
  | d + 1 => ⁅derived B d, derived B d⁆

instance derived_normal (B : Subgroup G) [B.Normal] (d : ℕ) : (derived B d).Normal := by
  induction d with
  | zero => exact inferInstanceAs B.Normal
  | succ d ih => rw [derived]; infer_instance

lemma derived_le (B : Subgroup G) (d : ℕ) : derived B d ≤ B := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (Subgroup.commutator_le_self _).trans ih

variable (K : I → Subgroup G)

def joint (S : Finset I) : Subgroup G := ⨆ i ∈ S, K i

lemma ker_le {i : I} {S : Finset I} (hi : i ∈ S) : K i ≤ joint K S :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

lemma joint_le {S : Finset I} {L : Subgroup G} (h : ∀ i ∈ S, K i ≤ L) :
    joint K S ≤ L := iSup_le fun i => iSup_le (h i)

lemma joint_mono {S T : Finset I} (h : S ⊆ T) : joint K S ≤ joint K T :=
  joint_le K fun _ hi => ker_le K (h hi)

@[simp] lemma joint_singleton (i : I) : joint K {i} = K i := by simp [joint]

lemma joint_insert [DecidableEq I] (S : Finset I) (i : I) :
    joint K (insert i S) = K i ⊔ joint K S := by
  refine le_antisymm (joint_le K fun j hj => ?_) (sup_le (ker_le K (Finset.mem_insert_self _ _))
    (joint_mono K (Finset.subset_insert _ _)))
  rcases Finset.mem_insert.mp hj with rfl | h
  · exact le_sup_left
  · exact (ker_le K h).trans le_sup_right

/-- Words trivial at every player in T. -/
def common (T : Finset I) : Subgroup G := ⨅ i ∈ T, K i

lemma common_mem {T : Finset I} {x : G} : x ∈ common K T ↔ ∀ i ∈ T, x ∈ K i := by
  simp only [common, Subgroup.mem_iInf]

/-- The stage indexed by s starts with agreement on every larger set. -/
def stage (s : ℕ) : Subgroup G := ⨅ S : Finset I, ⨅ (_ : s < S.card), joint K S

lemma stage_le {s : ℕ} {S : Finset I} (hs : s < S.card) : stage K s ≤ joint K S :=
  iInf_le_of_le S (iInf_le_of_le hs le_rfl)

lemma stage_mem {s : ℕ} {x : G} : x ∈ stage K s ↔
    ∀ S : Finset I, s < S.card → x ∈ joint K S := by
  simp only [stage, Subgroup.mem_iInf]

variable [∀ i, (K i).Normal]

instance joint_normal (S : Finset I) : (joint K S).Normal := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : joint K ∅ = ⊥ := by simp [joint]
    rw [he]
    infer_instance
  | @insert i S _ ih =>
    rw [joint_insert]
    infer_instance

instance common_normal (T : Finset I) : (common K T).Normal :=
  Subgroup.normal_iInf_normal (fun _ => Subgroup.normal_iInf_normal (fun _ => inferInstance))

instance stage_normal (s : ℕ) : (stage K s).Normal :=
  Subgroup.normal_iInf_normal (fun _ => Subgroup.normal_iInf_normal (fun _ => inferInstance))

lemma quotient_mono {B C : Subgroup G} [B.Normal] [C.Normal] {x y : G} (h : B ≤ C)
    (he : QuotientGroup.mk' B x = QuotientGroup.mk' B y) :
    QuotientGroup.mk' C x = QuotientGroup.mk' C y :=
  QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp he))

end CayleyGame
