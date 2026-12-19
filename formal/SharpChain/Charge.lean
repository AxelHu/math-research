import SharpChain.Windows
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The two one-sided maxima on a finite external support. -/

noncomputable section

namespace SharpChain

open scoped Classical

universe u
variable {α : Type u}

/-- Maximum weight, with the empty maximum defined to be zero. -/
def peak (w : α → ℝ) (s : Finset α) : ℝ :=
  if h : s.Nonempty then w (s.exists_max_image w h).choose else 0

theorem le_peak {w : α → ℝ} {s : Finset α} {x : α} (hx : x ∈ s) :
    w x ≤ peak w s := by
  have h : s.Nonempty := ⟨x, hx⟩
  rw [peak, dif_pos h]
  exact (s.exists_max_image w h).choose_spec.2 x hx

/-- A finite set of at most one point realizes the peak, including when
the candidate set is empty. -/
theorem peak_selection (w : α → ℝ) (s : Finset α) :
    ∃ t : Finset α, t ⊆ s ∧ (∀ ⦃x y⦄, x ∈ t → y ∈ t → x = y) ∧
      ∑ x ∈ t, w x = peak w s := by
  by_cases h : s.Nonempty
  · refine ⟨{(s.exists_max_image w h).choose}, ?_, ?_, ?_⟩
    · exact Finset.singleton_subset_iff.mpr (s.exists_max_image w h).choose_spec.1
    · intro x y hx hy
      exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
    · rw [Finset.sum_singleton, peak, dif_pos h]
  · exact ⟨∅, Finset.empty_subset s, by simp, by rw [peak, dif_neg h, Finset.sum_empty]⟩

namespace Window

variable [PartialOrder α] {K : Finset α} {x : α} (wx : Window K x)
variable (r : α → ℕ) (V : Finset α) (w : α → ℝ)

/-- Adjacent upper points that can be inserted under the same upper anchor. -/
def ups : Finset α :=
  V.filter fun y => r y = r x + 1 ∧ x < y ∧ y < wx.hi

/-- Adjacent lower points that can be inserted above the same lower anchor. -/
def downs : Finset α :=
  V.filter fun z => r x = r z + 1 ∧ z < x ∧ wx.lo < z

def up : ℝ := peak w (wx.ups r V)

def down : ℝ := peak w (wx.downs r V)

theorem up_ge {y : α} (hy : y ∈ V) (hr : r y = r x + 1) (hxy : x < y) (ht : y < wx.hi) :
    w y ≤ wx.up r V w :=
  le_peak (Finset.mem_filter.mpr ⟨hy, hr, hxy, ht⟩)

theorem down_ge {z : α} (hz : z ∈ V) (hr : r x = r z + 1) (hzx : z < x) (ht : wx.lo < z) :
    w z ≤ wx.down r V w :=
  le_peak (Finset.mem_filter.mpr ⟨hz, hr, hzx, ht⟩)

/-- The strict upper-anchor comparison is equivalent to sharing the anchor
for a pair of outside points in increasing order. -/
theorem upper_anchor {y : α} (wy : Window K y) (hxy : x < y) :
    y < wx.hi ↔ wx.hi = wy.hi := by
  constructor
  · intro hy
    exact le_antisymm (wx.hi_mono wy hxy) (wy.first wx.hi_mem hy)
  · intro h
    exact h.symm ▸ wy.above

theorem lower_anchor {z : α} (wz : Window K z) (hzx : z < x) :
    wx.lo < z ↔ wz.lo = wx.lo := by
  constructor
  · intro hz
    exact le_antisymm (wz.lo_mono wx hzx) (wz.last wx.lo_mem hz)
  · intro h
    exact h ▸ wz.below

end Window

end SharpChain
