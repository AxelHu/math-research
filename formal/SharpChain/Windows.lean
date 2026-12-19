import Mathlib.Data.Finset.Max
import Mathlib.Order.Monotone.Basic

/-! The part of a chain conflicting with one outside point.
Only the order and the forbidden-rectangle hypothesis are used. -/

namespace SharpChain

universe u

variable {α : Type u} [PartialOrder α]

/-- A strictly increasing integer rank with the local rectangle restriction. -/
structure RectRank (r : α → ℕ) : Prop where
  strict : StrictMono r
  forbid : ∀ {x y a b : α}, x < y → r y = r x + 1 →
    ¬ x ≤ a → ¬ a ≤ x → ¬ y ≤ b → ¬ b ≤ y →
    x < b → a < y → a < b → False

/-- All pairs in the finite set are comparable. -/
def LinearSet (K : Finset α) : Prop :=
  ∀ ⦃x y⦄, x ∈ K → y ∈ K → x ≤ y ∨ y ≤ x

/-- The closest chain points below and above a point outside the chain. -/
structure Window (K : Finset α) (x : α) where
  lo : α
  hi : α
  out : x ∉ K
  lo_mem : lo ∈ K
  hi_mem : hi ∈ K
  below : lo < x
  above : x < hi
  last : ∀ ⦃z⦄, z ∈ K → z < x → z ≤ lo
  first : ∀ ⦃z⦄, z ∈ K → x < z → hi ≤ z

variable {r : α → ℕ} {K : Finset α} {x y z : α}

theorem RectRank.no_middle (R : RectRank r) (h : r y = r x + 1)
    (hx : x < z) (hy : z < y) : False := by
  have hzy := R.strict hy
  rw [h] at hzy
  exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (R.strict hx))) hzy

theorem RectRank.same_rank (R : RectRank r) (h : r x = r y) (hne : x ≠ y) :
    ¬ x ≤ y := by
  intro hxy
  exact (R.strict (lt_of_le_of_ne hxy hne)).ne h

/-- On a finite chain the two anchors exist as soon as the point is bracketed.
In particular one can start with a chain containing the two formal endpoints. -/
theorem LinearSet.window_exists (hK : LinearSet K) (hr : StrictMono r) (hx : x ∉ K)
    (hl : ∃ p ∈ K, p < x) (hu : ∃ q ∈ K, x < q) : Nonempty (Window K x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hl
  obtain ⟨q, hq, hxq⟩ := hu
  obtain ⟨l, hl, hmax⟩ := (K.filter fun t => t < x).exists_max_image r
    ⟨p, Finset.mem_filter.mpr ⟨hp, hpx⟩⟩
  obtain ⟨u, hu, hmin⟩ := (K.filter fun t => x < t).exists_min_image r
    ⟨q, Finset.mem_filter.mpr ⟨hq, hxq⟩⟩
  obtain ⟨hlK, hlx⟩ := Finset.mem_filter.mp hl
  obtain ⟨huK, hxu⟩ := Finset.mem_filter.mp hu
  refine ⟨⟨l, u, hx, hlK, huK, hlx, hxu, ?_, ?_⟩⟩
  · intro t ht htx
    rcases hK ht hlK with h | h
    · exact h
    · by_contra h'
      have hlt := lt_of_le_of_ne h (fun e => h' e.ge)
      exact (hr hlt).not_ge (hmax t (Finset.mem_filter.mpr ⟨ht, htx⟩))
  · intro t ht hxt
    rcases hK huK ht with h | h
    · exact h
    · by_contra h'
      have hlt := lt_of_le_of_ne h (fun e => h' e.ge)
      exact (hr hlt).not_ge (hmin t (Finset.mem_filter.mpr ⟨ht, hxt⟩))

namespace Window

variable (wx : Window K x) (wy : Window K y)

theorem lo_mono (hxy : x < y) : wx.lo ≤ wy.lo :=
  wy.last wx.lo_mem (wx.below.trans hxy)

theorem hi_mono (hxy : x < y) : wx.hi ≤ wy.hi :=
  wx.first wy.hi_mem (hxy.trans wy.above)

/-- A lower neighbor with an earlier upper anchor sees that anchor as
incomparable with the upper endpoint of the edge. -/
theorem hi_incomparable (R : RectRank r) (h : r y = r x + 1)
    (ht : wx.hi < wy.hi) : (¬ y ≤ wx.hi) ∧ (¬ wx.hi ≤ y) := by
  have hne : y ≠ wx.hi := fun e => wy.out (e.symm ▸ wx.hi_mem)
  constructor
  · exact fun hy => ht.not_ge (wy.first wx.hi_mem (lt_of_le_of_ne hy hne))
  · exact fun hy => R.no_middle h wx.above (lt_of_le_of_ne hy hne.symm)

/-- The dual comparison for a later lower anchor. -/
theorem lo_incomparable (R : RectRank r) (h : r y = r x + 1)
    (ht : wx.lo < wy.lo) : (¬ x ≤ wy.lo) ∧ (¬ wy.lo ≤ x) := by
  have hne : x ≠ wy.lo := fun e => wx.out (e.symm ▸ wy.lo_mem)
  constructor
  · exact fun hx => R.no_middle h (lt_of_le_of_ne hx hne) wy.below
  · exact fun hx => ht.not_ge (wx.last wy.lo_mem (lt_of_le_of_ne hx hne.symm))

/-- The anchors on one side of an adjacent comparison agree. -/
theorem shared (hK : LinearSet K) (R : RectRank r) (hxy : x < y)
    (h : r y = r x + 1) : wx.lo = wy.lo ∨ wx.hi = wy.hi := by
  by_cases hl : wx.lo = wy.lo
  · exact Or.inl hl
  by_cases hu : wx.hi = wy.hi
  · exact Or.inr hu
  have hlo := wx.lo_incomparable wy R h (lt_of_le_of_ne (wx.lo_mono wy hxy) hl)
  have hhi := wx.hi_incomparable wy R h (lt_of_le_of_ne (wx.hi_mono wy hxy) hu)
  have hmid : wy.lo < wx.hi := by
    rcases hK wy.lo_mem wx.hi_mem with hle | hle
    · exact lt_of_le_of_ne hle (fun e => R.no_middle h wx.above (e ▸ wy.below))
    · exact (R.no_middle h wx.above (hle.trans_lt wy.below)).elim
  exact (R.forbid hxy h hlo.1 hlo.2 hhi.1 hhi.2 wx.above wy.below hmid).elim

theorem lower_unique (wz : Window K z) (hK : LinearSet K) (R : RectRank r)
    (hxy : x < y) (hzy : z < y) (hx : r y = r x + 1) (hz : r y = r z + 1)
    (h1 : wx.hi < wy.hi) (h2 : wz.hi < wy.hi) : x = z := by
  by_contra hne
  have eqr : r x = r z := Nat.add_right_cancel (hx.symm.trans hz)
  have hnx := R.same_rank eqr hne
  have hnz := R.same_rank eqr.symm (Ne.symm hne)
  rcases hK wx.hi_mem wz.hi_mem with h | h
  · have hs := wz.hi_incomparable wy R hz h2
    exact R.forbid hxy hx hnx hnz hs.1 hs.2 (wx.above.trans_le h) hzy wz.above
  · have hs := wx.hi_incomparable wy R hx h1
    exact R.forbid hxy hx hnx hnz hs.1 hs.2 wx.above hzy (wz.above.trans_le h)

theorem upper_unique (wz : Window K z) (hK : LinearSet K) (R : RectRank r)
    (hxy : x < y) (hxz : x < z) (hy : r y = r x + 1) (hz : r z = r x + 1)
    (h1 : wx.lo < wy.lo) (h2 : wx.lo < wz.lo) : y = z := by
  by_contra hne
  have eqr : r y = r z := hy.trans hz.symm
  have hny := R.same_rank eqr hne
  have hnz := R.same_rank eqr.symm (Ne.symm hne)
  rcases hK wy.lo_mem wz.lo_mem with h | h
  · have hs := wx.lo_incomparable wy R hy h1
    exact R.forbid hxy hy hs.1 hs.2 hny hnz hxz wy.below (h.trans_lt wz.below)
  · have hs := wx.lo_incomparable wz R hz h2
    exact R.forbid hxy hy hs.1 hs.2 hny hnz hxz (h.trans_lt wy.below) wz.below

end Window

end SharpChain
