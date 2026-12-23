import CutOverlaps.HistoryGuardPool
import Mathlib.Order.Filter.Curry

/-! Unlike a fixed-slope free subsystem, a packet may change its
length, slope and law at every step. Only the limiting frequencies
are common to the whole schedule. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

abbrev Index := ℝ × ℕ

def late : Filter Index := (𝓝[>] (0:ℝ)).curry atTop

instance : NeBot late := by
  refine ⟨fun eq => ?_⟩
  have h : ∀ᶠ _ in late, False := by rw [eq]; simp
  unfold late at h
  obtain ⟨t,h⟩ := (eventually_curry_iff.mp h).exists
  exact h.exists.choose_spec

structure Schedule (A : Type*) where
  n : ℕ → ℕ
  go : Tendsto n atTop atTop
  p : A → ℝ
  positive : ∀ a, 0 ≤ p a
  W : ℕ → Set (List A)
  len : ∀ i, ∀ w ∈ W i, w.length = n i
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ w ∈ W i, ∀ j ≤ n i, ∀ a : A,
    |((w.take j).count a : ℝ) - p a * j| ≤ ε * n i

namespace Schedule
variable [Fintype A] (r : Schedule A) (q : Frame A) (v : AbsoluteValue ℂ ℝ)

def weight (t : ℝ) (a : A) := t * (r.p a + t ^ Guard.Series.index a)

theorem weight_nonneg {t : ℝ} (ht : 0 ≤ t) (a : A) : 0 ≤ r.weight t a :=
  mul_nonneg ht (add_nonneg (r.positive a) (pow_nonneg ht _))

def drift := ∑ a, r.p a * Real.log (v (q.a a))

def bias (t : ℝ) := ∑ a, r.weight t a * Real.log (v (q.a a))

theorem bias_value (t : ℝ) :
    r.bias q v t = t * (r.drift q v + Series.change v q t) := by
  unfold bias drift Series.change
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [weight]; ring

theorem bias_small : Tendsto (r.bias q v) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [funext (r.bias_value q v)]
  simpa only [zero_mul] using (tendsto_id.mono_left (nhdsWithin_le_nhds
    (a := (0:ℝ)) (s := Ioi 0))).mul
    ((tendsto_const_nhds (x := r.drift q v)).add (Series.change_small v))

theorem orientation (active : ∃ a, v (q.a a) ≠ 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (r.drift q v ≤ 0 ∧ r.bias q v t < 0) ∨
      (0 ≤ r.drift q v ∧ 0 < r.bias q v t) := by
  rcases lt_trichotomy (r.drift q v) 0 with lo|eq|hi
  · filter_upwards [(Series.change_small v (q := q)).eventually (gt_mem_nhds (neg_pos.mpr lo)),
      self_mem_nhdsWithin] with t small ht
    exact Or.inl ⟨lo.le,by rw [bias_value]; exact mul_neg_of_pos_of_neg ht (by linarith)⟩
  · filter_upwards [Series.change_ne v active,self_mem_nhdsWithin] with t nz ht
    rw [bias_value,eq,zero_add]
    rcases lt_or_gt_of_ne (mul_ne_zero (ne_of_gt (show 0 < t from ht)) nz) with h|h
    · exact Or.inl ⟨le_rfl,h⟩
    exact Or.inr ⟨le_rfl,h⟩
  filter_upwards [(Series.change_small v (q := q)).eventually (lt_mem_nhds (neg_neg_of_pos hi)),
    self_mem_nhdsWithin] with t small ht
  exact Or.inr ⟨hi.le,by rw [bias_value]; exact mul_pos ht (by linarith)⟩

end Schedule

end CutOverlaps.History.Sets.Variation
