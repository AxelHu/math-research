import FiniteHeightDeficit.Area

/-! Summing lower bounds over the unaffected squares of a grid. -/

noncomputable section
namespace FiniteHeightDeficit
open Finset MeasureTheory intervalIntegral

variable {G : ℝ → ℝ → ℝ} {n : ℕ} {X : ℕ → ℝ} {C h : ℝ}

def tile (G : ℝ → ℝ → ℝ) (X : ℕ → ℝ) (z : ℕ × ℕ) :=
  area G (X z.1) (X (z.1+1)) (X z.2) (X (z.2+1))

theorem partition (hg : Continuous (Function.uncurry G)) (hx : Monotone X) (n : ℕ) :
    (∑ z ∈ grid n, tile G X z) = area G (X 0) (X n) (X 0) (X n) := by
  let H := fun j x => ∫ y in X j..X (j+1), G x y
  have hi (j : ℕ) : Continuous (H j) :=
    partial_continuous hg (hx (Nat.le_succ j))
  have hs (x : ℝ) : ∑ j ∈ range n, H j x = ∫ y in X 0..X n, G x y :=
    sum_integral_adjacent_intervals (a := X) fun _ _ =>
      (section_continuous hg x).intervalIntegrable _ _
  rw [grid, sum_product]
  unfold tile area
  rw [← sum_integral_adjacent_intervals (a := X) (n := n)
    (fun _ _ => (partial_continuous hg (hx (Nat.zero_le n))).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i _
  change (∑ j ∈ range n, ∫ x in X i..X (i+1), H j x) = _
  rw [← intervalIntegral.integral_finset_sum (s := range n) (f := H)
    (fun j _ => (hi j).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr (fun x _ => hs x)

theorem tile_nonnegative (hx : Monotone X)
    (h0 : ∀ x ∈ Set.Icc (X 0) (X n), ∀ y ∈ Set.Icc (X 0) (X n), 0 ≤ G x y)
    {z : ℕ × ℕ} (hz : z ∈ grid n) : 0 ≤ tile G X z := by
  simp only [grid, mem_product,mem_range] at hz
  apply intervalIntegral.integral_nonneg (hx (Nat.le_succ z.1))
  intro x hx'
  apply intervalIntegral.integral_nonneg (hx (Nat.le_succ z.2))
  intro y hy'
  exact h0 x ⟨(hx (Nat.zero_le z.1)).trans hx'.1, hx'.2.trans (hx hz.1)⟩
    y ⟨(hx (Nat.zero_le z.2)).trans hy'.1, hy'.2.trans (hx hz.2)⟩

theorem area_sum (hg : Continuous (Function.uncurry G)) (hx : Monotone X)
    (h0 : ∀ x ∈ Set.Icc (X 0) (X n), ∀ y ∈ Set.Icc (X 0) (X n), 0 ≤ G x y)
    {S : Finset ℝ} (hk : ∀ z ∈ clear X n S, C ≤ tile G X z) :
    (↑(clear X n S).card : ℝ) * C ≤ area G (X 0) (X n) (X 0) (X n) := by
  have hsub : clear X n S ⊆ grid n := sdiff_subset
  calc
    _ = ∑ _z ∈ clear X n S, C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ clear X n S, tile G X z := sum_le_sum hk
    _ ≤ ∑ z ∈ grid n, tile G X z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ hz _ => tile_nonnegative hx h0 hz)
    _ = _ := partition hg hx n

end FiniteHeightDeficit
