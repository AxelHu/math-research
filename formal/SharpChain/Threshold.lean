import SharpChain.Augment
import SharpChain.Charge

/-! Applying the augmentation theorem to the actual two threshold levels.
The ambient type need not be finite. -/

noncomputable section

namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} [PartialOrder α]
variable {K : Finset α} (V : Finset α) (r : α → ℕ) (w : α → ℝ)
variable (i : ℕ) (a b : ℝ) (W : ∀ x ∈ V, Window K x)

/-- Points of the outside support at rank `i` with mass at least `a`. -/
def slice : Finset α :=
  V.filter fun x => r x = i ∧ a ≤ w x

omit [PartialOrder α] in
theorem slice_spec {V : Finset α} {r : α → ℕ} {w : α → ℝ} {i : ℕ} {a : ℝ}
    (x : slice V r w i a) : x.val ∈ V ∧ r x.val = i ∧ a ≤ w x.val :=
  Finset.mem_filter.mp x.property

def sliceEdge (x : slice V r w i a) (y : slice V r w (i+1) b) : Prop :=
  x.val < y.val

def sliceLow (x : slice V r w i a) : Prop :=
  (W x.val (slice_spec x).1).up r V w < b

def sliceHigh (y : slice V r w (i+1) b) : Prop :=
  (W y.val (slice_spec y).1).down r V w < a

variable {V r w i a b}

omit [PartialOrder α] in
private theorem rank_step (x : slice V r w i a) (y : slice V r w (i+1) b) :
    r y.val = r x.val + 1 := by
  rw [(slice_spec x).2.1, (slice_spec y).2.1]

theorem slice_fourFree (hr : RectRank r) : FourFree (sliceEdge V r w i a b) := by
  intro x x' y y' hxy hxy' hx'y hx'y'
  by_cases hl : x.val = x'.val
  · exact Or.inl (Subtype.ext hl)
  by_cases hu : y.val = y'.val
  · exact Or.inr (Subtype.ext hu)
  have er := (slice_spec x).2.1.trans (slice_spec x').2.1.symm
  have es := (slice_spec y).2.1.trans (slice_spec y').2.1.symm
  exact (hr.forbid hxy (rank_step x y) (hr.same_rank er hl)
    (hr.same_rank er.symm (Ne.symm hl)) (hr.same_rank es hu)
    (hr.same_rank es.symm (Ne.symm hu)) hxy' hx'y hx'y').elim

theorem slice_low_earlier {x : slice V r w i a} {y : slice V r w (i+1) b}
    (he : sliceEdge V r w i a b x y) (hl : sliceLow V r w i a b W x) :
    (W x.val (slice_spec x).1).hi < (W y.val (slice_spec y).1).hi := by
  let wx := W x.val (slice_spec x).1
  let wy := W y.val (slice_spec y).1
  refine lt_of_le_of_ne (wx.hi_mono wy he) ?_
  intro h
  have hle := wx.up_ge r V w (slice_spec y).1 (rank_step x y) he
    ((wx.upper_anchor wy he).mpr h)
  exact (not_lt_of_ge ((slice_spec y).2.2.trans hle)) hl

theorem slice_high_later {x : slice V r w i a} {y : slice V r w (i+1) b}
    (he : sliceEdge V r w i a b x y) (hu : sliceHigh V r w i a b W y) :
    (W x.val (slice_spec x).1).lo < (W y.val (slice_spec y).1).lo := by
  let wx := W x.val (slice_spec x).1
  let wy := W y.val (slice_spec y).1
  refine lt_of_le_of_ne (wx.lo_mono wy he) ?_
  intro h
  have hle := wy.down_ge r V w (slice_spec x).1 (rank_step x y) he
    ((wy.lower_anchor wx he).mpr h)
  exact (not_lt_of_ge ((slice_spec x).2.2.trans hle)) hu

/-- All hypotheses for the two-vertex construction follow from actual order
comparisons and the weights used to define the two one-sided maxima. -/
theorem slice_conditions (hK : LinearSet K) (hr : RectRank r) :
    LightConditions (sliceEdge V r w i a b)
      (sliceLow V r w i a b W) (sliceHigh V r w i a b W) where
  base := slice_fourFree hr
  disjoint := by
    intro x y he hl hu
    have h1 := slice_low_earlier W he hl
    have h2 := slice_high_later W he hu
    rcases (W x.val (slice_spec x).1).shared (W y.val (slice_spec y).1) hK hr he
      (rank_step x y) with h | h
    · exact h2.ne h
    · exact h1.ne h
  left := by
    intro x z y ex ez lx lz
    exact Subtype.ext ((W x.val (slice_spec x).1).lower_unique
      (W y.val (slice_spec y).1) (W z.val (slice_spec z).1) hK hr ex ez
      (rank_step x y) (rank_step z y) (slice_low_earlier W ex lx) (slice_low_earlier W ez lz))
  right := by
    intro x y z ey ez ly lz
    exact Subtype.ext ((W x.val (slice_spec x).1).upper_unique
      (W y.val (slice_spec y).1) (W z.val (slice_spec z).1) hK hr ey ez
      (rank_step x y) (rank_step x z) (slice_high_later W ey ly) (slice_high_later W ez lz))

/-- The two conclusions needed by the numerical edge bound, on the same
augmented graph. This statement also covers empty cuts. -/
theorem threshold_augmentation (hK : LinearSet K) (hr : RectRank r)
    (i : ℕ) (a b : ℝ) (w : α → ℝ) :
    let E := sliceEdge V r w i a b
    let L := sliceLow V r w i a b W
    let U := sliceHigh V r w i a b W
    FourFree (augment E L U) ∧
      missingCount (augment E L U) = missingCount E + (outsideCount L + outsideCount U) :=
  ⟨(slice_conditions W hK hr).fourFree, missingCount_augment _ _ _⟩

end SharpChain
