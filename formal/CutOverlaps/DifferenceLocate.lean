import CutOverlaps.DifferenceDepth

/-! Uniform finite nodes for every nonnegligible difference
of products ending in the same long suffix. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components Angles Phase

variable {A K : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] {g : A → ℂ → ℂ} {I J : Set ℂ}
    {r : RegularSystem g I J} [CompactSpace I] (s : Presentation r.inner K)
    (d : Distortion.Data g I)

include d s in
theorem locate (moves : Avoid.Moving r.inner) (z : I)
    (R : ℕ) {u : ℝ} (pu : 0 < u) (lt : u < 1) :
    ∃ (q : ℕ) (v : Fin q → Path A) (B : ℝ), 1 ≤ B ∧
      ∀ᶠ n : ℕ in atTop, ∀ x : Path A, ∀ y ∈ (Guarded.suffix A u n).atPoint x,
      period ((R+1)*n) ≤ gap r n x y → ∃ i, Located r n x y (s.point (v i)) B := by
  obtain ⟨q,pq,residual⟩ := depth d.small.1 d.small.2 pu R
  obtain ⟨v,inj⟩ := nodes s moves q
  obtain ⟨D,pd,frame⟩ := frames d inj
  obtain ⟨L,M,pl,pm,hol⟩ := tube r d.compact
  obtain ⟨C,δ,pc,pos,fit⟩ := uniform I q pd pl pm
  let B := max (max 1 (2*C)) ((C+1)*d.maximum^2)
  have first : max 1 (2*C) ≤ B := le_max_left _ _
  refine ⟨q,v,B,(le_max_left _ _).trans first,?_⟩
  filter_upwards [Anchor.suffix_size lt pu.le,small d.small.1.le d.small.2 pu pos D,
    residual C pc] with n len short paid
  intro x y same large
  let m := Signal.linearLevel u n
  let w := shift (n-m:ℕ) x
  obtain ⟨good,high,cap⟩ := bounds d z m w
  have label : block (n-m) m y = block (n-m) m x := by
    rw [←TestGeometry.shifted m (n-m) y,←TestGeometry.shifted m (n-m) x]
    exact same
  refine peak d z pq pc ((le_max_right _ _).trans first) (le_max_right _ _)
    len label ?_ ?_
  · intro E nn samples
    exact fit (pull g m w) _ _ _ E good cap
      ((mul_le_mul_of_nonneg_left high pd.le).trans_lt short) nn (frame z m w)
      (hol m (n-m) w x y) samples
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ good.le high q)
    (by positivity : 0 ≤ 2*C)).trans (paid.trans large)

end CutOverlaps.Interpolate
