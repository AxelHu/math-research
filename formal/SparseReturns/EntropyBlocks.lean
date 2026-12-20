import SparseReturns.Grid

/-! # Entropy of successive blocks after multiplication by a frequency -/

open Real MeasureTheory Filter TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem pair_subadditive {α β : Type*} [Fintype α] [Fintype β]
    {f : ℝ → α} {g : ℝ → β} (hf : Observation f) (hg : Observation g) :
    entropy μ (fun x => (f x,g x)) ≤ entropy μ f + entropy μ g := by
  let w : α × β → ℝ := fun a => mass μ f a.1 * mass μ g a.2
  have hw : ∀ i, 0 ≤ w i := fun _ => mul_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _)
  have hs : ∑ i, w i = 1 := by
    unfold w
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hg.sum_mass μ, mul_one, hf.sum_mass μ]
  have hp : ∀ᵐ x ∂μ, 0 < w (f x, g x) := by
    filter_upwards [mass_positive_ae μ f,mass_positive_ae μ g] with x hx hy
    exact mul_pos hx hy
  refine ((hf.pair hg).cross_entropy hw hs.le hp).trans (le_of_eq ?_)
  rw [hf.entropy_eq μ, hg.entropy_eq μ,
    ← integral_add (hf.integrable μ (fun a => -log (mass μ f a)))
      (hg.integrable μ (fun a => -log (mass μ g a)))]
  apply integral_congr_ae
  filter_upwards [mass_positive_ae μ f,mass_positive_ae μ g] with x hx hy
  simp only [w,Real.log_mul hx.ne' hy.ne', neg_add]

theorem grid_product (d L : ℕ) :
    gridEntropy μ (d*L) ≤ gridEntropy μ d + entropy μ (fun x => cell L ((d:ℝ)*x)) := by
  have hd := cell_obs d
  have ht := scaled_obs L d
  apply le_trans _ (pair_subadditive hd ht)
  apply entropy_refine μ (hd.pair ht) (cell_obs _)
  intro x y he
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj he
  rw [cell_eq, digit_product, digit_product, cell_eq.mp h₀,cell_eq.mp h₁]

theorem coarser_grid (d : ℕ) {L : ℕ} (hL : 0 < L) :
    gridEntropy μ d ≤ gridEntropy μ (d*L) := by
  apply entropy_refine μ (cell_obs _) (cell_obs _)
  intro x y hxy
  rw [cell_eq, digit_product, digit_product] at hxy
  apply cell_eq.mpr
  have hx := digit_bounds hL ((d:ℝ)*x)
  have hy := digit_bounds hL ((d:ℝ)*y)
  rcases lt_trichotomy (digit d x) (digit d y) with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show digit d x+1 ≤ digit d y by omega)
      (Int.natCast_nonneg L)
    linarith
  · exact h
  · have hh := mul_le_mul_of_nonneg_left (show digit d y+1 ≤ digit d x by omega)
      (Int.natCast_nonneg L)
    linarith

omit [IsProbabilityMeasure μ] in
theorem scaled_doubling (h₂ : Invariant μ 2) (L k n : ℕ) :
    entropy μ (fun x => cell L (((k*2^n : ℕ):ℝ)*x)) =
      entropy μ (fun x => cell L ((k:ℝ)*x)) := by
  unfold entropy
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : mass μ (fun x => cell L (((k*2^n : ℕ):ℝ)*x)) i =
      mass μ (fun x => cell L ((k:ℝ)*x)) i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,mass_scale h₂,ih]
  rw [he]

theorem repeated_blocks (h₂ : Invariant μ 2) (k r n : ℕ) :
    gridEntropy μ (k*2^(r*n)) ≤ gridEntropy μ k +
      n * entropy μ (fun x => cell (2^r) ((k:ℝ)*x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, ← mul_assoc]
    have h := grid_product (μ:=μ) (k*2^(r*n)) (2^r)
    rw [scaled_doubling h₂] at h
    push_cast
    linarith

end
end SparseReturns
