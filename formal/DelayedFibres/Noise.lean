import DelayedFibres.Conditioned

/-! Removing two noise terms after conditioning on the sum of the first coordinates. -/
noncomputable section
namespace DelayedFibres

open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω)
variable (k : Ω → K)
variable {G : Type*} [AddCommGroup G]
variable (t u v r s : Ω → G)

omit [AddCommGroup G] in
/-- Variation of a conditional entropy under the replacement of the list of
inputs by its sum. Only the two one-sided entropy bounds are needed here. -/
theorem coarsening_cost (list : Ω → X) (a b : Ω → G)
    (ha : CE μ k a ≤ CE μ k t)
    (hb : CE μ (finer k a) b ≤ CE μ (finer k list) u) :
    CE μ (finer k t) u - CE μ (finer k list) u ≤
        CE μ k (finer t u) - CE μ k (finer a b) := by
  rw [CE_chain, CE_chain]
  linarith only [ha, hb]

/-- The two noisy readings reveal little of the difference when their
remaining conditional uncertainty is large. No independence is assumed. -/
theorem remove_noise :
    CE μ (finer k t) (v - u - t) ≤
        CE μ k (r + v) + CE μ (finer k t) (s + u)
          - CE μ (finer (finer k t) (finer v u)) (finer r s) + CE μ k (r - s) := by
  let base := finer k t
  let c := v - u - t
  let pq := finer (r + v) (s + u)
  have hx : CE μ base c + CE μ (finer base c) pq =
      CE μ base pq + CE μ (finer base pq) c := CE_exchange μ base c pq
  have h₁ : CE μ base pq ≤ CE μ k (r + v) + CE μ base (s + u) :=
    (CE_pair_le _ _ _ _).trans (add_le_add (CE_condition _ _ _ _) le_rfl)
  have h₂ : CE μ (finer base (finer v u)) (finer r s) ≤ CE μ (finer base c) pq := by
    refine le_trans (CE_mono μ (finer base (finer v u)) (finer r s) pq ?_)
      (CE_coarse μ (finer base (finer v u)) (finer base c) pq ?_)
    · intro x y he hp
      have hv : v x = v y := (Prod.mk.inj (Prod.mk.inj he).2).1
      have hu : u x = u y := (Prod.mk.inj (Prod.mk.inj he).2).2
      have h₃ : r x + v x = r y + v y := (Prod.mk.inj hp).1
      have h₄ : s x + u x = s y + u y := (Prod.mk.inj hp).2
      rw [hv] at h₃
      rw [hu] at h₄
      exact Prod.ext (add_right_cancel h₃) (add_right_cancel h₄)
    · intro x y he
      have ht : t x = t y := (Prod.mk.inj (Prod.mk.inj he).1).2
      have hv : v x = v y := (Prod.mk.inj (Prod.mk.inj he).2).1
      have hu : u x = u y := (Prod.mk.inj (Prod.mk.inj he).2).2
      refine Prod.ext (Prod.mk.inj he).1 ?_
      change v x - u x - t x = v y - u y - t y
      rw [ht, hv, hu]
  have h₃ : CE μ (finer base pq) c ≤ CE μ k (r - s) := by
    refine le_trans (CE_mono μ (finer base pq) c (r - s) ?_)
      (CE_coarse μ (finer base pq) k (r - s) ?_)
    · intro x y he hr
      have ht : t x = t y := (Prod.mk.inj (Prod.mk.inj he).1).2
      have hp : r x + v x = r y + v y := (Prod.mk.inj (Prod.mk.inj he).2).1
      have hq : s x + u x = s y + u y := (Prod.mk.inj (Prod.mk.inj he).2).2
      have hsub (z : Ω) : (r z + v z) - (s z + u z) = (r - s) z + (v z - u z) := by
        rw [Pi.sub_apply, add_sub_add_comm]
      have hd := congrArg₂ (· - ·) hp hq
      dsimp only at hd
      rw [hsub, hsub, hr] at hd
      exact congrArg₂ (· - ·) (add_left_cancel hd) ht
    · intro x y he
      exact (Prod.mk.inj (Prod.mk.inj he).1).1
  change CE μ base c ≤ CE μ k (r + v) + CE μ base (s + u)
    - CE μ (finer base (finer v u)) (finer r s) + CE μ k (r - s)
  linarith only [hx, h₁, h₂, h₃]

end DelayedFibres
