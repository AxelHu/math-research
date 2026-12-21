import CutOverlaps.PastCompact
import CutOverlaps.FirstReport

/-! Signed homotheties preserve every unoriented line.
Their exact multiplier costs only a symbol count vector, even
with negative factors and arbitrary distinct contraction ratios. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Past
open Transfer Packet
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {t : A → ℝ}

def signedScalar (s : A → RatioMark K) (t : A → ℝ) :=
  ∀ a x, (s a).act x = t a • x

theorem scalar_word (scalar : signedScalar s t) (n : ℕ) (x : Path A) (z : Space K) :
    (multiply s n x).act z = (∏ i ∈ range n, t (x i)) • z := by
  induction n generalizing z with
  | zero => rw [range_zero,prod_empty,one_smul]; rfl
  | succ n ih =>
    change (multiply s n x).act ((s (x n)).act z) = _
    rw [prod_range_succ,scalar,ih,mul_smul]

theorem scalar_invariant (scalar : signedScalar s t) (u : Space K) : invariantLine s u := by
  intro n x z
  let R := multiply s n x
  have inj : Function.Injective R.act := by
    intro y w eq
    have zero := R.metric y w
    rw [eq,dist_self] at zero
    exact dist_eq_zero.mp ((mul_eq_zero.mp zero.symm).resolve_left R.pos.ne')
  apply inj
  have e := R.rotate_scaled u z 1
  rw [one_smul,one_smul] at e
  refine e.symm.trans ?_
  unfold R
  rw [scalar_word scalar,scalar_word scalar,project,real_inner_smul_right,
    project,smul_sub,mul_smul]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A)

theorem scalar_rate (scalar : signedScalar s t) : rateOf s p ≤ 0 := by
  apply le_of_tendsto_of_tendsto (rate_limit s p)
    (Similarity.negligible (Fintype.card A)) (Eventually.of_forall ?_)
  intro n
  refine div_le_div_of_nonneg_right (le_trans ?_ (Similarity.price p n)) (Nat.cast_nonneg n)
  apply Components.entropy_refinement
  intro x y h
  rw [Similarity.counts_at] at h
  change Similarity.tally n y = Similarity.tally n x at h
  apply (product_eq s n x y).mpr
  apply RatioMark.ext
  · apply AddMonoidHom.ext
    intro z
    refine (scalar_word scalar n y z).trans (Eq.trans ?_ (scalar_word scalar n x z).symm)
    rw [Similarity.scalars t n y,Similarity.scalars t n x,h]
  rw [RatioMark.ratio_word,RatioMark.ratio_word,Similarity.scalars (fun a => (s a).ratio) n y,
    Similarity.scalars (fun a => (s a).ratio) n x,h]

end CutOverlaps.Dictionary.Past
