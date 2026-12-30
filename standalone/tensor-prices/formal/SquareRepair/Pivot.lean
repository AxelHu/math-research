module
public import SquareRepair.BlockedRank

/-!
# Maximal extensions of one minor at successive scales
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

variable {K R C I J : Type*} [Field K]

structure Good (A : Matrix R C K) (ρ : R → I) (σ : C → J)
    (S : Finset (R × C)) : Prop where
  rows : Set.InjOn (fun e : R × C => ρ e.1) S
  cols : Set.InjOn (fun e : R × C => σ e.2) S
  minor : Nonsingular A S

lemma good_empty (A : Matrix R C K) (ρ : R → I) (σ : C → J) :
    Good A ρ σ ∅ := by
  refine ⟨by simp, by simp, ?_⟩
  simp [minor_iff]

variable [DecidableEq R] [DecidableEq C] [DecidableEq I] [DecidableEq J]

lemma good_step (A : Matrix R C K) (ρ : R → I) (σ : C → J) (D : ℕ)
    (P : Pool R C) (ht : P.thin ρ σ D) (S : Finset (R × C)) (hs : Good A ρ σ S) :
    ∃ T : Finset (R × C), Good A ρ σ T ∧ S ⊆ T ∧ T ⊆ S ∪ P.rows ×ˢ P.cols ∧
      (P.mat A).rank ≤ (2 * D + 1) * T.card := by
  classical
  let F := (S ∪ P.rows ×ˢ P.cols).powerset.filter
    (fun T => Good A ρ σ T ∧ S ⊆ T)
  have hF : S ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr subset_union_left, hs, Subset.rfl⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image F card ⟨S,hF⟩
  obtain ⟨hsub, hg, hst⟩ := mem_filter.mp hT
  have hlim := mem_powerset.mp hsub
  obtain ⟨b,hb⟩ := solve_minor A T hg.minor
  refine ⟨T, hg, hst, hlim, pool_rank A ρ σ D P ht T b ?_⟩
  intro x hx hfx y hy hfy
  by_contra hz
  have hn : (x,y) ∉ T := fun h => hfx (mem_image_of_mem _ h)
  have hnew : Good A ρ σ (insert (x,y) T) := by
    refine ⟨?_, ?_, insert_minor A T hg.minor _ hn (b y) (hb y) hz⟩
    · rw [coe_insert, Set.injOn_insert (show (x,y) ∉ (T : Set (R × C)) from hn)]
      exact ⟨hg.rows, fun h => hfx (mem_image.mpr h)⟩
    · rw [coe_insert, Set.injOn_insert (show (x,y) ∉ (T : Set (R × C)) from hn)]
      exact ⟨hg.cols, fun h => hfy (mem_image.mpr h)⟩
  have hf : insert (x,y) T ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hnew, hst.trans (subset_insert _ _)⟩
    exact insert_subset (mem_union_right _ (mk_mem_product hx hy)) hlim
  have hle := hmax _ hf
  rw [card_insert_of_notMem hn] at hle
  omega

end
end PhasePrices.SquareRepair
