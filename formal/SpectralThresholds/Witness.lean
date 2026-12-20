import SpectralThresholds.Small

/-! One normalization for sparse labels and for masses on nested grids. -/

noncomputable section
namespace SpectralThresholds
open Filter Finset Real
open scoped Topology

/-- The analytic part of both witnesses. Given the dyadic error estimate
for the resulting law, every integer bound and its little-oh improvement
follow from the caps, at the same time as critical divergence. -/
theorem normalized_witness {s a v C : ℕ → ℝ}
    (hs : DecreasingFromOne s) (h0 : Tendsto s atTop (𝓝 0))
    (ha : ∀ k, 0 ≤ a k) (hv : ∀ k, 0 ≤ v k) (hC : ∀ k, 0 ≤ C k)
    (hcap : ∀ k, C (k+1) * v (k+1) ≤ drop s (k+1))
    (h : ¬ Summable (fun k => a k * v k)) :
    ∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ v k) ∧
      (¬ Summable (fun k => a k * p k)) ∧
      (∀ n, ∑ i ∈ range n, a i * p i ≤ log (1 + ∑ i ∈ range n, a i * v i)) ∧
      ∀ ε : ℕ → ℝ, DecreasingFromOne ε → (∀ m, 0 ≤ ε m) →
        (∀ j : ℕ, ε (2^j) ≤ ∑' i : ℕ, C (i+(j+1)) * p (i+(j+1))) →
        (∀ m, 0 < m → ε m ≤ s m) ∧
        ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ε m ≤ δ * s m := by
  let q := fun k => a k * v k
  have hq (k) : 0 ≤ q k := mul_nonneg (ha k) (hv k)
  let F := fun k => reservoir q (k+1)
  let p := fun k => v k / F k
  have heq : (fun k => a k * p k) = thin q := by
    funext k
    exact (mul_div_assoc _ _ _).symm
  have hp (k) : 0 ≤ p k ∧ p k ≤ v k :=
    ⟨div_nonneg (hv k) (reservoir_pos hq _).le, div_le_self (hv k) (reservoir_one hq _)⟩
  refine ⟨p, hp, heq.symm ▸ thin_diverges hq h, ?_, ?_⟩
  · intro n
    change ∑ i ∈ range n, (fun k => a k * p k) i ≤ _
    rw [heq]
    exact thin_prefix hq n
  intro ε he hen herr
  let d := fun k => C k * p k
  have hd (k) : 0 ≤ d (k+1) := mul_nonneg (hC _) (hp _).1
  refine ⟨envelope_all_ranks hs h0 he hd (fun k =>
    (mul_le_mul_of_nonneg_left (hp _).2 (hC _)).trans (hcap k)) herr, ?_⟩
  have hm : Monotone F := fun _ _ hij => reservoir_mono hq (Nat.succ_le_succ hij)
  have ht : Tendsto F atTop atTop :=
    (reservoir_grows hq h).comp (tendsto_add_atTop_nat 1)
  apply small_envelope hs h0 he hen hd hm (fun k => (reservoir_pos hq (k+1)).le) ht _ herr
  intro k
  unfold d p
  rw [mul_left_comm, mul_div_cancel₀ _ (show F (k+1) ≠ 0 from (reservoir_pos hq _).ne')]
  exact hcap k

end SpectralThresholds
