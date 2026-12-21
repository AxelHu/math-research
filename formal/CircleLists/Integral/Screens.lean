import CircleLists.Integral.Spectral

/-! The nested screens realize the exact required masks on any measurable space. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I X Y : Type*}

theorem tree_bounds (m : I → ℕ) (b n : ℕ) (p : ℕ → ℝ)
    (hn : 0 ≤ p n) (hp : p 0 = 1) (hd : ∀ k < n, p (k+1) ≤ p k) (i j : I) :
    ‖treeGram (tagAt m b) p n i j‖ ≤ 1 := by
  have hs (k : ℕ) (hk : k ∈ range n) : 0 ≤ p k - p (k+1) :=
    sub_nonneg.mpr (hd k (mem_range.mp hk))
  have h1 (k : ℕ) : 0 ≤ sameCell (tagAt m b k) i j := by
    unfold sameCell
    split <;> norm_num
  have h2 (k : ℕ) : sameCell (tagAt m b k) i j ≤ 1 := by
    unfold sameCell
    split <;> norm_num
  unfold treeGram
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hn
    (sum_nonneg fun k hk => mul_nonneg (hs k hk) (h1 k)))]
  refine (add_le_add_right (sum_le_sum (s := range n) fun k hk =>
    mul_le_of_le_one_right (hs k hk) (h2 k)) _).trans ?_
  rw [sum_range_sub', hp]
  linarith

variable [MeasurableSpace X] [MeasurableSpace Y] {V : X × Y → ℂ} {p : X × Y → ℕ → ℝ}

theorem screen_mask (m : I → ℕ) (b : ℕ) {n : ℕ}
    (hcut : Cutoffs V p n) (hp : ∀ k ≤ n, Measurable (fun z => p z k)) :
    Mask (screens p m b n) where
  meas i j := by
    refine (hp n le_rfl).add (Finset.measurable_sum (range n) fun k hk => ?_)
    have h := mem_range.mp hk
    exact ((hp k h.le).sub (hp (k+1) h)).mul_const _
  cap z i j := tree_bounds m b n (p z) (hcut.terminal z) (hcut.start z) (hcut.nested z) i j

/-- The only analytic test is the L² bound for the line kernel at the
frequency difference. Equal frequencies may occur with multiplicity. -/
def GapTests (μ : Measure X) (ν : Measure Y) (P : I → X × Y → ℂ)
    (p : X × Y → ℕ → ℝ) (r : I → ℝ) (m : I → ℕ) (b n : ℕ) (u : ℝ) : Prop :=
  ∀ i j, m i ≠ m j →
    ∀ k < n, (b : ℝ)^k ≤ |r i - r j| → |r i - r j| ≤ (b : ℝ)^(k+1) →
      LineBound μ ν (phaseKernel P p i j k) u

theorem one_pair
    {μ : Measure X} {ν : Measure Y} {P : I → X × Y → ℂ}
    {r : I → ℝ} {m : I → ℕ} {b n : ℕ} {u : ℝ}
    (hb : 0 < b) (hc : ∀ i, m i < b^n) (hr : ∀ i, UnitCell (m i) (r i))
    (ht : GapTests μ ν P p r m b n u) (i j : I) (hd : m i ≠ m j)
    (hcol : ∀ k < n, tagAt m b k i % 3 = tagAt m b k j % 3) :
    LineBound μ ν (difference P (screens p m b n) i j) u := by
  obtain ⟨k, hk, hdiff, he⟩ := highest hc hd
  have h3 := digit_gap (pow_pos hb k) (hr i) (hr j) hdiff (hcol k hk)
  have h4 := block_span (pow_pos hb (k+1)) (hr i) (hr j) he
  rw [Nat.cast_pow] at h3 h4
  have hform : difference P (screens p m b n) i j = phaseKernel P p i j k := by
    funext z
    simp only [difference, screens, phaseKernel, block_entry m b n k hk _ i j hdiff he]
  rw [hform]
  exact ht i j hd k hk h3 h4

end CircleLists.Integral
