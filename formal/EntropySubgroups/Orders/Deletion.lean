import EntropySubgroups.Countable.Defs
import EntropySubgroups.Cover.Profile
import EntropyIncrements.Countable.Boxes

/-!
# Deletion costs for independent coordinates

Telescope the gains from adding a fresh copy in any order. Each gain
is bounded by the corresponding singleton gain, which is at most the
loss from deleting that coordinate. The deficits themselves converge
along the same rectangular restrictions for all retained blocks.
-/

noncomputable section

open Finset Real Filter EntropyIncrements.Gauss
open scoped Topology

namespace EntropySubgroups.Orders

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    {G : Type*} [AddCommGroup G] {w : ∀ i, Ω i → ℝ}

/-- The bound before taking limits, allowing distinct input laws. -/
theorem doubling_le_sum_D [∀ i, Fintype (Ω i)] (hw : ∀ i x, 0 < w i x)
    (hs : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G) :
    doubling (weight w) (Cover.Y X) ≤ ∑ i, Cover.D w X (univ.erase i) := by
  have h (s : Finset I) : Cover.profile w X s ≤ ∑ i ∈ s, Cover.D w X (univ.erase i) := by
    induction s using Finset.induction_on with
    | empty => rw [Cover.profile_empty hs, sum_empty]
    | @insert i s hi ih =>
      have hstep := Cover.profile_diminishing hw hs X (empty_subset s) hi
      rw [Cover.profile_empty hs, sub_zero] at hstep
      have hsingle := Cover.profile_compl_le_D hw hs X (univ.erase i)
      rw [compl_erase, compl_univ] at hsingle
      rw [sum_insert hi]
      exact sub_le_iff_le_add.mp (hstep.trans hsingle) |>.trans (add_le_add_right ih _)
  rw [← Cover.profile_univ]
  exact h univ

/-- No summand depends on an independently chosen cutoff. -/
theorem cut_D_tendsto {s : ∀ i, ℕ → Finset (Ω i)}
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (hmono : ∀ i, Monotone (s i)) (hcover : ∀ i x, ∃ n, x ∈ s i n)
    (X : ∀ i, Ω i → G) (t : Finset I) :
    Tendsto (fun n => Cover.D (fun i => cutWeight (w i) (s i n))
      (fun i (x : ↥(s i n)) => X i x.val) t) atTop (𝓝 (deficit w X t)) :=
  (cutWeight_discreteEntropy_tendsto hw hs he hmono hcover X univ).sub
    (cutWeight_discreteEntropy_tendsto hw hs he hmono hcover X t)

theorem deficit_nonneg (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (X : ∀ i, Ω i → G) (t : Finset I) :
    0 ≤ deficit w X t := by
  choose s hne hmono hcover using fun i => mass_exhaustion (hw i) (hs i)
  exact ge_of_tendsto' (cut_D_tendsto hw hs he hmono hcover X t) fun n =>
    Cover.D_nonneg (fun i => cutWeight_pos (hw i) (s i n))
      (fun i => cutWeight_sum (hw i) (hne i n)) (fun i x => X i x.val) t

end EntropySubgroups.Orders
