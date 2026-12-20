import ChainSpectra.Tower
import Mathlib.SetTheory.Ordinal.Family

/-! The largest perfect subset of a closed set, defined without
any choice of stabilization ordinal. -/

open Set Order
namespace ChainSpectra

universe u v

variable {X : Type u} [TopologicalSpace X] {P K : Set X}

def kernel (K : Set X) : Set X := {x | ∃ P ⊆ K, Perfect P ∧ x ∈ P}

theorem kernel_subset (K : Set X) : kernel K ⊆ K := by
  rintro _ ⟨_,hs,_,hx⟩
  exact hs hx

theorem perfect_subset_tower (hp : Perfect P) (hs : P ⊆ K) (a : Ordinal.{v}) :
    P ⊆ tower K a := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [tower_zero] using hs
  | succ a ih =>
    rw [tower_next]
    exact subset_inter ih ((perfect_iff_eq_derivedSet.mp hp).subset.trans
      (derivedSet_mono _ _ ih))
  | limit a ha ih =>
    rw [tower_limit _ ha]
    exact subset_iInter fun b => ih b.val b.property

theorem stable_kernel {a : Ordinal.{v}} (hp : Perfect (tower K a)) :
    kernel K = tower K a := by
  apply Subset.antisymm
  · rintro _ ⟨P,hs,h,x⟩
    exact perfect_subset_tower h hs a x
  · exact fun _ h => ⟨_,tower_subset K a,hp,h⟩

theorem stabilizes [T1Space X] (hc : IsClosed K) :
    ∃ a : Ordinal.{u}, Perfect (tower K a) := by
  have h := not_injective_of_ordinal (tower K : Ordinal.{u} → Set X)
  obtain ⟨a,b,he,hne⟩ := Function.not_injective_iff.mp h
  obtain ⟨i,j,hij,heq⟩ : ∃ i j : Ordinal.{u}, i < j ∧ tower K i = tower K j := by
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact ⟨a,b,hlt,he⟩
    · exact ⟨b,a,hlt,he.symm⟩
  refine ⟨i,perfect_iff_eq_derivedSet.mpr ?_⟩
  rw [← tower_succ hc]
  exact Subset.antisymm (heq.subset.trans (tower_anti K (succ_le_of_lt hij)))
    (tower_anti K (le_succ i))

theorem kernel_perfect [T1Space X] (hc : IsClosed K) : Perfect (kernel K) := by
  obtain ⟨_,hp⟩ := stabilizes hc
  rwa [stable_kernel hp]

end ChainSpectra
