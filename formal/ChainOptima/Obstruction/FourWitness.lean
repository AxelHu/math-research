import ChainOptima.Obstruction.FourGap

/-! Arbitrarily large optimal positive cores among ties, but failure
of the common margin even on a section where all cores are unique. -/

noncomputable section
namespace ChainOptima.Obstruction.Four

open SharpChain SharpChain.Sample MeasureTheory Node
open scoped Classical

def tie (n : ℕ) := law 1 (scale n * r n) (scale n ^ 2) (scale n)
def side (n : ℕ) := law 1 0 (r n ^ 2) (r n)

instance tie_finite (n : ℕ) : IsFiniteMeasure (tie n) := (tie_good n).finite
instance side_finite (n : ℕ) : IsFiniteMeasure (side n) := (side_good (r_pos n).le).finite

theorem tie_models (n : ℕ) : Models (tie n) 1 (scale n * r n) (scale n ^ 2) (scale n) :=
  (tie_good n).models

theorem side_models (n : ℕ) : Models (side n) 1 0 (r n ^ 2) (r n) :=
  (side_good (r_pos n).le).models

theorem tie_best (n : ℕ) : BestChain (tie n) (branch (n+1)) := by
  apply (tie_models n).best_iff.mpr
  refine ⟨branch_linear _,?_⟩
  rw [(tie_models n).terminal,probe,scale]
  ring

theorem tie_card (n : ℕ) : n < (positiveCore (atom (tie n)) (branch (n+1))).card := by
  let f := fun i : ℕ => spine (i+1)
  have hi : Function.Injective f := fun _ _ he => Nat.succ.inj (Node.spine.inj he)
  have hs : (Finset.range (n+1)).image f ⊆ positiveCore (atom (tie n)) (branch (n+1)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [branch_mem]
      change i+1 ≤ n+1
      exact Finset.mem_range.mp hi
    rw [tie_models n (f i)]
    exact mul_pos (scale_pos n) (r_pos i)
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hi,Finset.card_range] at hh
  exact hh

theorem no_margin {L : ℝ} (hl : 1 < L) (F : Finset Node) : ∃ n, ¬ Margin F L (side n) := by
  let i := F.sup depth
  have hnot : spine (i+1) ∉ F := by
    intro hx
    have hh : depth (spine (i+1)) ≤ i := Finset.le_sup hx
    exact Nat.not_succ_le_self i hh
  obtain ⟨k,hk⟩ := r_small (by norm_num : (0:ℝ) ≤ 2) (mul_pos (sub_pos.mpr hl) (r_pos i))
  let n := max i k
  have hu : 2*r n < (L-1)*r i :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (r_anti.antitone (le_max_right i k))
      (by norm_num)) hk
  let T := prefixSet (n+1)
  have hi : spine (i+1) ∈ T := by
    rw [show T = prefixSet (n+1) by rfl,prefix_mem]
    exact Nat.succ_le_succ (le_max_left i k)
  have ht : LinearSet T := by
    have hh : T ⊆ branch (n+1) := Finset.subset_insert _ _
    exact fun _ _ hx hy => branch_linear _ (hh hx) (hh hy)
  letI : DecidableEq Node := fun x y => Classical.propDecidable (x = y)
  have hb : atom (side n) (spine (i+1)) ≤ (side n).real ((T \ F : Finset Node) : Set Node) :=
    measureReal_mono (Set.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hi,hnot⟩))
  rw [side_models n _,w] at hb
  have he : (side n).real T = 1+r n*(1-r n) := by
    rw [(side_models n).real]
    exact prefix_next _ _ _ _ _
  refine ⟨n,fun hm => ?_⟩
  have hh := hm T ht
  rw [measureReal_compl T.measurableSet,(side_models n).value,he] at hh
  have hh' := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (sub_nonneg.mpr hl.le))).trans hh
  linarith only [hh',mul_lt_mul_of_pos_right hu (r_pos n)]

end ChainOptima.Obstruction.Four
