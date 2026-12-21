import CriticalPartners.Mutual
import CriticalPartners.Growth

/-! Actual mutual singularity for laws with the prescribed prefix masses.
No independence theorem is assumed in the passage from prefixes to measures. -/

noncomputable section

namespace CriticalPartners

open Filter Finset Real MeasureTheory
open scoped Topology

variable {q q' : ℝ → ℝ} {g : ℕ → ℝ} {t τ : ℝ} {D : ℕ}

theorem distinct_probabilities (hg : SourceBudget g)
    (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹)
    (hr : AnalyticAt ℝ q' 0) (hr₀ : q' 0 = 2⁻¹)
    (hne : ¬ (q =ᶠ[𝓝 0] q')) :
    ∀ᶠ i in atTop, guard (ratio g i) ≤
      (probability q (ratio g) i - probability q' (ratio g) i) ^ 2 := by
  have hdiff : ¬∀ᶠ x in 𝓝 0, (q - q') x = 0 := by
    intro he
    exact hne (he.mono (fun _ hi => sub_eq_zero.mp hi))
  obtain ⟨m, f, hf, hne₀, he⟩ :=
    (hq.sub hr).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hdiff
  have hsq : ∀ᶠ x in 𝓝 0, (q x - q' x) ^ 2 = x ^ (m * 2) * (f ^ 2) x := by
    filter_upwards [he] with x hx
    simp only [Pi.sub_apply, sub_zero, smul_eq_mul] at hx
    rw [hx, mul_pow, pow_mul, Pi.pow_apply]
  have hpos : ∀ᶠ i in atTop, 0 < slow (ratio g i) := by
    filter_upwards [(time_limit hg.ratio_limit).eventually (eventually_gt_atTop 0)]
      with i hi
    exact inv_pos.mpr hi
  have hgain := gain_from_factor (hf.pow 2)
    (show 0 < 1 * (f ^ 2) 0 by rw [one_mul, Pi.pow_apply]; exact sq_pos_of_ne_zero hne₀)
    hsq (slow_limit hg.ratio_limit) hpos (guard_below_powers hg.ratio_limit)
  filter_upwards [hgain, probability_tail hg.ratio_limit hq hq₀,
    probability_tail hg.ratio_limit hr hr₀] with i hi hiq hir
  rw [hiq, hir]
  have hp : 0 < guard (ratio g i) := rpow_pos_of_pos (hg.ratio_pos i) _
  linarith only [hi, hp]

theorem array_separation (w p r : ℕ → ℝ) (n : ℕ) :
    separation (array w p 0 n) (array w r 0 n) =
      ∑ i ∈ Ico 0 n, (free w i : ℝ) * (p i - r i) ^ 2 := by
  unfold separation
  rw [Fintype.sum_sigma]
  simp only [array, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sum_coe_sort (Ico 0 n) (fun i => (free w i : ℝ) * (p i - r i) ^ 2)

theorem separated_germs (hg : SourceBudget g) (ht : 0 ≤ t) (ht' : t < D)
    (hτ : |τ| = 1) (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹)
    (hr : AnalyticAt ℝ q' 0) (hr₀ : q' 0 = 2⁻¹)
    (hne : ¬ (q =ᶠ[𝓝 0] q')) :
    Tendsto (fun n : ℕ => separation
      (array (rate D t τ (ratio g)) (probability q (ratio g)) 0 n)
      (array (rate D t τ (ratio g)) (probability q' (ratio g)) 0 n)) atTop atTop := by
  let w := rate D t τ (ratio g)
  let p := probability q (ratio g)
  let r := probability q' (ratio g)
  let v (i : ℕ) := guard (ratio g i)
  obtain ⟨C, _, hC⟩ := finite_head (f := fun i => (free w i : ℝ) *
      (v i - (p i - r i) ^ 2))
    ((distinct_probabilities hg hq hq₀ hr hr₀ hne).mono (fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hi)))
  apply tendsto_atTop.2
  intro B
  filter_upwards [(many_guarded_bits hg ht ht' hτ).eventually
    (eventually_ge_atTop (B + C))] with n hn
  have h₁ : (∑ i ∈ Ico 0 n, (free w i : ℝ)) * v n -
      ∑ i ∈ Ico 0 n, (free w i : ℝ) * (p i - r i) ^ 2 ≤ C := by
    rw [sum_mul, ← sum_sub_distrib]
    apply le_trans _ (hC (Ico 0 n))
    apply sum_le_sum
    intro i hi
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub
      (guard_antitone hg.ratio_antitone hg.ratio_pos (mem_Ico.mp hi).2.le) le_rfl)
      (Nat.cast_nonneg _)
  rw [array_separation]
  change B + C ≤ (∑ i ∈ Ico 0 n, (free w i : ℝ)) * v n at hn
  change B ≤ ∑ i ∈ Ico 0 n, (free w i : ℝ) * (p i - r i) ^ 2
  linarith only [h₁, hn]

/-- It suffices to read each finite prefix on the same underlying space
with the two mass bounds. This includes the geometrically coded law when
the forced zero blocks make the half-open cube coding unambiguous. -/
theorem singular_germs (hg : SourceBudget g) (ht : 0 ≤ t) (ht' : t < D)
    (hτ : |τ| = 1) (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹)
    (hr : AnalyticAt ℝ q' 0) (hr₀ : q' 0 = 2⁻¹)
    (hne : ¬ (q =ᶠ[𝓝 0] q')) {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (read : ∀ n, X → BitIndices (rate D t τ (ratio g)) 0 n → Bool)
    (hμ : ∀ n, PrefixBound μ (read n)
      (array (rate D t τ (ratio g)) (probability q (ratio g)) 0 n))
    (hν : ∀ n, PrefixBound ν (read n)
      (array (rate D t τ (ratio g)) (probability q' (ratio g)) 0 n)) :
    μ ⟂ₘ ν :=
  singular_of_separation read (fun n => array_range _ _ _ 0 n) (fun n => array_range _ _ _ 0 n)
    hμ hν (separated_germs hg ht ht' hτ hq hq₀ hr hr₀ hne)

end CriticalPartners
