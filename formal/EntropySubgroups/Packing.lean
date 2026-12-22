import EntropySubgroups.Finite
import EntropySubgroups.Countable.Truncation
import EntropySubgroups.Orders.Deletion

/-!
# Fractional entropy powers for countable laws

A single exhaustion by finite rectangles approximates all the block entropies
and the entropy of the sum of two independent copies. Uniform control of the
quotient entropies preserves the separation hypothesis up to any positive slack.
-/

noncomputable section

open Finset Real Filter Topology EntropyIncrements.Gauss
namespace EntropySubgroups

variable {I B G : Type*} [Fintype I] [DecidableEq I] [Fintype B]
  {Ω : I → Type*} [AddCommGroup G] {w : ∀ i, Ω i → ℝ}
  (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
  (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
  (X : ∀ i, Ω i → G)

include hw hs he

theorem doubling_nonnegative : 0 ≤ countableDoubling (weight w) (Cover.Y X) := by
  choose s hne hmono hcover using fun i => mass_exhaustion (hw i) (hs i)
  refine ge_of_tendsto' (cut_doubling_tendsto hw hs he hmono hcover X) fun n => ?_
  have hp := weight_pos (fun i => cutWeight_pos (hw i) (s i n))
  have ht := weight_sum (fun i => cutWeight_sum (hw i) (hne i n))
  exact gain_nonneg _ _ _ _ hp ht hp ht

/-- The entropy power inequality on every discrete abelian group.
The empty set may occur among the blocks. Repeated blocks are allowed. -/
theorem packing (block : B → Finset I) (lam : B → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    {d : ℝ} (haway : Away (weight w) (Cover.Y X) d) :
    (∑ j, lam j * exp (-(2 * deficit w X (block j)))) ≤
      1 + loss (countableDoubling (weight w) (Cover.Y X)) d * ((∑ j, lam j) - 1) := by
  choose s hne hmono hcover using fun i => mass_exhaustion (hw i) (hs i)
  let v := fun n i => cutWeight (w i) (s i n)
  let U := fun n i (x : ↥(s i n)) => X i x.1
  let K := countableDoubling (weight w) (Cover.Y X)
  let K' := fun n => doubling (weight (v n)) (Cover.Y (U n))
  let D := fun n j => Cover.D (v n) (U n) (block j)
  have hK : Tendsto K' atTop (𝓝 K) := cut_doubling_tendsto hw hs he hmono hcover X
  have hD (j : B) : Tendsto (fun n => D n j) atTop (𝓝 (deficit w X (block j))) :=
    Orders.cut_D_tendsto hw hs he hmono hcover X (block j)
  have hl : Tendsto (fun n => ∑ j, lam j * exp (-(2 * D n j))) atTop
      (𝓝 (∑ j, lam j * exp (-(2 * deficit w X (block j))))) :=
    tendsto_finset_sum _ fun j _ => (Real.continuous_exp.continuousAt.tendsto.comp
      (((hD j).const_mul 2).neg)).const_mul _
  have hε (ε : ℝ) (hε : 0 < ε) :
      (∑ j, lam j * exp (-(2 * deficit w X (block j)))) ≤
        1 + loss K (d-ε) * ((∑ j, lam j) - 1) := by
    have hkp := (loss_continuous.tendsto (K, d-ε)).comp
      (hK.prodMk_nhds (tendsto_const_nhds (x := d-ε)))
    refine le_of_tendsto_of_tendsto hl
      ((hkp.mul_const ((∑ j, lam j)-1)).const_add 1) ?_
    filter_upwards [cut_eventually_separated hw hs he hmono hcover X haway hε] with n hn
    exact finite_packing (fun i => cutWeight_pos (hw i) (s i n))
      (fun i => cutWeight_sum (hw i) (hne i n)) (U n) block lam hlam hpack hn
  have hd : Tendsto (fun ε : ℝ => d-ε) (𝓝[>] 0) (𝓝 d) := by
    simpa using (tendsto_const_nhds (x := d)).sub
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))))
  have hkp := (loss_continuous.tendsto (K,d)).comp
    ((tendsto_const_nhds (x := K)).prodMk_nhds hd)
  refine ge_of_tendsto ((hkp.mul_const ((∑ j, lam j)-1)).const_add 1) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hpos
  exact hε ε hpos

end EntropySubgroups
