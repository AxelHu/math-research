import EntropySubgroups.Orders.Deletion
import EntropySubgroups.Countable.TruncDoubling

/-!
# Independent copies, deletion, and separation from subgroups

The general doubling estimate and all deficits pass to the limit on
one sequence of finite boxes. For identical laws the deletion costs
coincide. The same monotonicity applied in each quotient gives a
one-step bound on the loss of separation.
-/

noncomputable section

open Finset Real Filter EntropyIncrements.Gauss
open scoped Topology

namespace EntropySubgroups.Orders

variable {G : Type*} [AddCommGroup G]

/-- Each omitted coordinate is charged once. No identical-distribution
hypothesis is needed until the deletion costs are identified. -/
theorem countableDoubling_le_sum_deficit {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} {w : ∀ i, A i → ℝ}
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (X : ∀ i, A i → G) :
    countableDoubling (weight w) (Cover.Y X) ≤ ∑ i, deficit w X (univ.erase i) := by
  choose s hne hmono hcover using fun i => mass_exhaustion (hw i) (hs i)
  have hD := tendsto_finset_sum (s := univ)
    (f := fun i n => Cover.D (fun j => cutWeight (w j) (s j n))
      (fun j (x : ↥(s j n)) => X j x.val) (univ.erase i))
    (a := fun i => deficit w X (univ.erase i))
    (fun i _ => cut_D_tendsto hw hs he hmono hcover X (univ.erase i))
  exact le_of_tendsto_of_tendsto' (cut_doubling_tendsto hw hs he hmono hcover X) hD fun n =>
    doubling_le_sum_D (fun i => cutWeight_pos (hw i) (s i n))
      (fun i => cutWeight_sum (hw i) (hne i n)) (fun i x => X i x.val)

variable {Ω : Type*} (w : Ω → ℝ) (X : Ω → G)

theorem iid_deficit_erase (hs : HasSum w 1) {n : ℕ} (j : Fin (n+1)) :
    deficit (fun _ : Fin (n+1) => w) (fun _ => X) (univ.erase j) =
      iidEntropy w X (n+1) - iidEntropy w X n := by
  unfold deficit subsetEntropy
  rw [countableEntropy_erase_eq_iidEntropy w X hs j]
  rfl

theorem iidEntropy_mono (hw : ∀ x, 0 < w x) (hs : HasSum w 1)
    (he : Summable (fun x => w x * (-log (w x)))) (n : ℕ) :
    iidEntropy w X n ≤ iidEntropy w X (n+1) := by
  rw [← sub_nonneg, ← iid_deficit_erase w X hs (0 : Fin (n+1))]
  exact deficit_nonneg (fun _ => hw) (fun _ => hs) (fun _ => he) _ _

private theorem iid_gap (n : ℕ) (V : AddSubgroup G) :
    countableGap (weight (fun _ : Fin n => w)) (Cover.Y (fun _ : Fin n => X)) V =
      iidEntropy w (QuotientAddGroup.mk' V ∘ X) n +
      (log (Nat.card V) - iidEntropy w X n) / 2 := by
  simp only [countableGap, Cover.Y, iidEntropy, Function.comp_apply, map_sum]
  rfl

theorem away_iid_succ (hw : ∀ x, 0 < w x) (hs : HasSum w 1)
    (he : Summable (fun x => w x * (-log (w x)))) (n : ℕ) {d : ℝ}
    (haway : Away (weight (fun _ : Fin n => w)) (Cover.Y (fun _ : Fin n => X)) d) :
    Away (weight (fun _ : Fin (n+1) => w)) (Cover.Y (fun _ : Fin (n+1) => X))
      (d - (iidEntropy w X (n+1) - iidEntropy w X n) / 2) := by
  intro V hV
  have h := haway V hV
  rw [iid_gap] at h ⊢
  linarith only [h, iidEntropy_mono w (QuotientAddGroup.mk' V ∘ X) hw hs he n]

theorem countableDoubling_iid_le (hw : ∀ x, 0 < w x) (hs : HasSum w 1)
    (he : Summable (fun x => w x * (-log (w x)))) (n : ℕ) :
    countableDoubling (weight (fun _ : Fin (n+1) => w)) (Cover.Y (fun _ : Fin (n+1) => X))
      ≤ ((n : ℝ)+1) * (iidEntropy w X (n+1) - iidEntropy w X n) := by
  refine (countableDoubling_le_sum_deficit (fun _ : Fin (n+1) => hw)
    (fun _ => hs) (fun _ => he) (fun _ => X)).trans_eq ?_
  simp only [iid_deficit_erase w X hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add_one]

end EntropySubgroups.Orders
