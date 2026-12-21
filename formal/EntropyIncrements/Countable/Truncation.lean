import EntropyIncrements.Embedding.RealSignal
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Discrete entropy along finite restrictions

Several labels may give the same signal. We first sum their unnormalized
weights on each fibre. For a retained label its own weight is a lower
bound for the fibre mass, so the original label entropy dominates every
truncation. Normalization contributes an explicit log-mass term.

The main limit is a net over all finite sets ordered by inclusion. The
sequence version therefore allows any increasing exhaustion, including
one with empty initial sets.
-/

noncomputable section

open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss

variable {Ω G : Type*}

open Classical in
/-- The full mass of the fibre of the signal through the given label. -/
def countableAtom (w : Ω → ℝ) (Y : Ω → G) (i : Ω) : ℝ :=
  ∑' j, if Y j = Y i then w j else 0

/-- Entropy of the signal, with each label charged for its whole fibre. -/
def countableEntropy (w : Ω → ℝ) (Y : Ω → G) : ℝ :=
  ∑' i, w i * (-log (countableAtom w Y i))

open Classical in
/-- Fibre mass restricted to a finite set, before normalization. -/
def partialAtom (w : Ω → ℝ) (Y : Ω → G) (s : Finset Ω) (i : Ω) : ℝ :=
  ∑ j ∈ s, if Y j = Y i then w j else 0

/-- Entropy charge on the retained labels at their original weights. -/
def partialEntropy (w : Ω → ℝ) (Y : Ω → G) (s : Finset Ω) : ℝ :=
  ∑ i ∈ s, w i * (-log (partialAtom w Y s i))

section Bounds

variable (w : Ω → ℝ) (Y : Ω → G) (hw : ∀ i, 0 < w i) (hw1 : HasSum w 1)

include hw hw1

open Classical in
theorem countableAtom_summable (i : Ω) :
    Summable (fun j => if Y j = Y i then w j else 0) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hw1.summable
  · split <;> simp [(hw j).le]
  · split <;> simp [(hw j).le]

theorem weight_le_countableAtom (i : Ω) : w i ≤ countableAtom w Y i := by
  classical
  have h := (countableAtom_summable w Y hw hw1 i).le_tsum i (fun j _ => by
    split <;> simp [(hw j).le])
  simpa only [countableAtom, if_true] using h

theorem countableAtom_pos (i : Ω) : 0 < countableAtom w Y i :=
  (hw i).trans_le (weight_le_countableAtom w Y hw hw1 i)

theorem countableAtom_le_one (i : Ω) : countableAtom w Y i ≤ 1 := by
  classical
  calc
    _ ≤ ∑' j, w j := (countableAtom_summable w Y hw hw1 i).tsum_le_tsum
      (fun j => by split <;> simp [(hw j).le]) hw1.summable
    _ = 1 := hw1.tsum_eq

omit hw1 in
theorem weight_le_partialAtom {s : Finset Ω} {i : Ω} (hi : i ∈ s) :
    w i ≤ partialAtom w Y s i := by
  classical
  have h := single_le_sum (f := fun j => if Y j = Y i then w j else 0)
    (fun j _ => by
      dsimp only
      split <;> simp [(hw j).le]) hi
  simpa only [partialAtom, if_true] using h

theorem partialAtom_le_countableAtom (s : Finset Ω) (i : Ω) :
    partialAtom w Y s i ≤ countableAtom w Y i := by
  classical
  exact (countableAtom_summable w Y hw hw1 i).sum_le_tsum s
    (fun j _ => by split <;> simp [(hw j).le])

theorem partialAtom_tendsto_countableAtom (i : Ω) :
    Tendsto (fun s : Finset Ω => partialAtom w Y s i) atTop (𝓝 (countableAtom w Y i)) :=
  (countableAtom_summable w Y hw hw1 i).hasSum

end Bounds

private theorem charge_bound {p a : ℝ} (hp : 0 < p) (hpa : p ≤ a) (ha : a ≤ 1) :
    ‖p * (-log a)‖ ≤ p * (-log p) := by
  rw [Real.norm_of_nonneg (mul_nonneg hp.le
    (neg_nonneg.mpr (log_nonpos (hp.le.trans hpa) ha)))]
  exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hp hpa)) hp.le

theorem countableEntropy_summable (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hw1 : HasSum w 1)
    (hent : Summable (fun i => w i * (-log (w i)))) :
    Summable (fun i => w i * (-log (countableAtom w Y i))) :=
  Summable.of_norm_bounded hent fun i => charge_bound (hw i)
    (weight_le_countableAtom w Y hw hw1 i) (countableAtom_le_one w Y hw hw1 i)

theorem partialEntropy_tendsto_countableEntropy (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hw1 : HasSum w 1)
    (hent : Summable (fun i => w i * (-log (w i)))) :
    Tendsto (partialEntropy w Y) atTop (𝓝 (countableEntropy w Y)) := by
  classical
  let f (s : Finset Ω) (i : Ω) :=
    if i ∈ s then w i * (-log (partialAtom w Y s i)) else 0
  have hlim (i : Ω) : Tendsto (fun s => f s i) atTop
      (𝓝 (w i * (-log (countableAtom w Y i)))) := by
    have h := partialAtom_tendsto_countableAtom w Y hw hw1 i
    refine ((h.log (countableAtom_pos w Y hw hw1 i).ne').neg.const_mul (w i)).congr' ?_
    filter_upwards [eventually_ge_atTop ({i} : Finset Ω)] with s hs
    have hi : i ∈ s := singleton_subset_iff.mp hs
    exact (if_pos hi).symm
  have hb (s : Finset Ω) (i : Ω) : ‖f s i‖ ≤ w i * (-log (w i)) := by
    have hu := countableAtom_le_one w Y hw hw1 i
    by_cases hi : i ∈ s
    · simp only [f, if_pos hi]
      exact charge_bound (hw i) (weight_le_partialAtom w Y hw hi)
        ((partialAtom_le_countableAtom w Y hw hw1 s i).trans hu)
    · simp only [f, if_neg hi, norm_zero]
      exact (norm_nonneg _).trans (charge_bound (hw i) (weight_le_countableAtom w Y hw hw1 i) hu)
  have hd := tendsto_tsum_of_dominated_convergence (f := f) hent hlim (Eventually.of_forall hb)
  refine hd.congr' (Eventually.of_forall fun s => ?_)
  rw [tsum_eq_sum (s := s) (fun i hi => if_neg hi)]
  exact sum_congr rfl fun i hi => if_pos hi

/-- Restricting labels and dividing by the retained mass scales each
restricted fibre by exactly the same factor. -/
theorem discreteAtom_normalize (w : Ω → ℝ) (Y : Ω → G) (s : Finset Ω) (i : ↥s) :
    discreteAtom (fun j : ↥s => w j.1 / (∑ k ∈ s, w k)) (fun j => Y j.1) i =
      partialAtom w Y s i.1 / (∑ k ∈ s, w k) := by
  classical
  unfold discreteAtom partialAtom
  rw [s.sum_subtype (p := fun j => j ∈ s) (fun _ => Iff.rfl)
    (fun j => if Y j = Y i.1 then w j else 0), Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

/-- Exact normalization identity on any finite set of positive mass. -/
theorem discreteEntropy_normalize (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (s : Finset Ω) (hs : 0 < ∑ j ∈ s, w j) :
    discreteEntropy (fun i : ↥s => w i.1 / (∑ j ∈ s, w j)) (fun i => Y i.1) =
      partialEntropy w Y s / (∑ j ∈ s, w j) + log (∑ j ∈ s, w j) := by
  let T := ∑ j ∈ s, w j
  have ht : 0 < T := hs
  calc
    _ = ∑ i ∈ s, w i / T * (-log (partialAtom w Y s i / T)) := by
      rw [s.sum_subtype (p := fun i => i ∈ s) (fun _ => Iff.rfl)
        (fun i => w i / T * (-log (partialAtom w Y s i / T)))]
      unfold discreteEntropy
      refine sum_congr rfl fun i _ => ?_
      rw [discreteAtom_normalize]
    _ = ∑ i ∈ s, (w i * (-log (partialAtom w Y s i)) + w i * log T) / T := by
      refine sum_congr rfl fun i hi => ?_
      have ha := (hw i).trans_le (weight_le_partialAtom w Y hw hi)
      rw [log_div ha.ne' ht.ne']
      ring
    _ = _ := by
      rw [← Finset.sum_div, sum_add_distrib, ← Finset.sum_mul, add_div]
      change partialEntropy w Y s / T + T * log T / T = partialEntropy w Y s / T + log T
      rw [mul_div_cancel_left₀ _ ht.ne']

/-- The normalized finite entropies converge along the inclusion net.
Sets of zero mass occur only outside an eventual tail of this net. -/
theorem discreteEntropy_tendsto_countableEntropy_finset (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hw1 : HasSum w 1)
    (hent : Summable (fun i => w i * (-log (w i)))) :
    Tendsto (fun s : Finset Ω =>
      discreteEntropy (fun i : ↥s => w i.1 / (∑ j ∈ s, w j)) (fun i => Y i.1))
      atTop (𝓝 (countableEntropy w Y)) := by
  have hm : Tendsto (fun s : Finset Ω => ∑ j ∈ s, w j) atTop (𝓝 1) := hw1
  have he := partialEntropy_tendsto_countableEntropy w Y hw hw1 hent
  have h := (he.div hm one_ne_zero).add (hm.log one_ne_zero)
  rw [div_one, log_one, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually (Ioi_mem_nhds zero_lt_one)] with s hs
  exact (discreteEntropy_normalize w Y hw s hs).symm

theorem tendsto_finset_exhaustion (s : ℕ → Finset Ω) (hmono : Monotone s)
    (hcover : ∀ i, ∃ n, i ∈ s n) : Tendsto s atTop atTop :=
  hmono.tendsto_atTop_finset hcover

/-- Any increasing exhaustion gives the same entropy limit, with no
injectivity assumption on the signal and no restriction on early sets. -/
theorem discreteEntropy_tendsto_countableEntropy (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hw1 : HasSum w 1)
    (hent : Summable (fun i => w i * (-log (w i))))
    (s : ℕ → Finset Ω) (hmono : Monotone s) (hcover : ∀ i, ∃ n, i ∈ s n) :
    Tendsto (fun n =>
      discreteEntropy (fun i : ↥(s n) => w i.1 / (∑ j ∈ s n, w j)) (fun i => Y i.1))
      atTop (𝓝 (countableEntropy w Y)) :=
  (discreteEntropy_tendsto_countableEntropy_finset w Y hw hw1 hent).comp
    (tendsto_finset_exhaustion s hmono hcover)

end EntropyIncrements.Gauss
