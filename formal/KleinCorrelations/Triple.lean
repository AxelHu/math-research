import KleinCorrelations.Cyclic
import Mathlib.GroupTheory.Commutator.Finite

/-! # Triple commutators supported at one player -/

namespace KleinCorrelations

open scoped commutatorElement
open Subgroup

lemma commute_join {G : Type*} [Group G] {A M R : Subgroup G}
    [A.Normal] [M.Normal] [R.Normal] (join : M ⊔ R = ⊤) :
    ⁅A, (⊤ : Subgroup G)⁆ ≤ ⁅A,M⁆ ⊔ ⁅A,R⁆ := by
  rw [commutator_comm A ⊤, commutator_comm A M, commutator_comm A R]
  exact collect join.ge le_rfl

/-- One distinguished kernel N and two cyclic quotients. -/
lemma triple_kernels {G : Type*} [Group G] {N M R : Subgroup G}
    [N.Normal] [M.Normal] [R.Normal] (nm : N ⊔ M = ⊤) (nr : N ⊔ R = ⊤)
    (mr : M ⊔ R = ⊤) [IsCyclic (G ⧸ M)] [IsCyclic (G ⧸ R)] :
    ⁅⁅N, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ ≤ ⁅⁅N,M⁆,R⁆ ⊔ ⁅⁅N,R⁆,M⁆ := by
  rw [cyclic_kernel nm, cyclic_kernel nr, sup_comm]
  exact commute_join mr

variable {I : Type*} {F : I → Type*} [∀ i, Group (F i)]

/-- Entries at i of elements of H trivial at j. -/
def pairKernel (H : Subgroup (∀ i, F i)) (i j : I) : Subgroup (F i) :=
  (H ⊓ (Pi.evalMonoidHom F j).ker).map (Pi.evalMonoidHom F i)

lemma pairKernel_normal (H : Subgroup (∀ i, F i)) (i j : I)
    (onto : H.map (Pi.evalMonoidHom F i) = ⊤) : (pairKernel H i j).Normal := by
  constructor
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ g
  obtain ⟨y, hy, rfl⟩ := mem_map.mp (onto.ge (mem_top g))
  refine ⟨y * x * y⁻¹, ⟨H.mul_mem (H.mul_mem hy hx) (H.inv_mem hy), ?_⟩, ?_⟩
  · exact Subgroup.Normal.conj_mem inferInstance _ hx' y
  · rw [map_mul, map_mul, map_inv]

private lemma isolate {A B C K : Subgroup (∀ i, F i)} [K.Normal]
    (h : A ≤ K ∨ B ≤ K ∨ C ≤ K) : ⁅⁅A,B⁆,C⁆ ≤ K := by
  rcases h with ha | hb | hc
  · have hab : ⁅A,B⁆ ≤ K := (commutator_mono ha le_rfl).trans (commutator_le_left _ _)
    exact (commutator_mono hab le_rfl).trans (commutator_le_left _ _)
  · have hab : ⁅A,B⁆ ≤ K := (commutator_mono le_rfl hb).trans (commutator_le_right _ _)
    exact (commutator_mono hab le_rfl).trans (commutator_le_left _ _)
  · exact (commutator_mono le_rfl hc).trans (commutator_le_right _ _)

variable [DecidableEq I]

/-- A triple commutator of pair kernels lifts to a member of the
derived subgroup supported on the single remaining coordinate. -/
theorem isolated_triple (H : Subgroup (∀ i, F i)) (i j k l : I)
    (cover : ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l) :
    ⁅⁅pairKernel H i j, pairKernel H i k⁆, pairKernel H i l⁆.map
      (MonoidHom.mulSingle F i) ≤ ⁅H,H⁆ := by
  simp only [pairKernel, ← map_commutator]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have he : MonoidHom.mulSingle F i (Pi.evalMonoidHom F i x) = x := by
    funext t
    change Pi.mulSingle i (x i) t = x t
    by_cases hti : t = i
    · subst t
      exact Pi.mulSingle_eq_same _ _
    rw [Pi.mulSingle_eq_of_ne hti, eq_comm]
    change x ∈ (Pi.evalMonoidHom F t).ker
    refine isolate ?_ hx
    rcases (cover t).resolve_left hti with rfl | rfl | rfl
    · exact .inl inf_le_right
    · exact .inr (.inl inf_le_right)
    · exact .inr (.inr inf_le_right)
  rw [he]
  have h : ⁅H ⊓ (Pi.evalMonoidHom F j).ker, H ⊓ (Pi.evalMonoidHom F k).ker⁆ ≤ H :=
    (commutator_mono inf_le_left inf_le_left).trans (commutator_le_self H)
  exact commutator_mono h inf_le_left hx

end KleinCorrelations
