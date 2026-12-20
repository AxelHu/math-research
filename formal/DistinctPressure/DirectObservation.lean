import DistinctPressure.DirectSeparation
import Mathlib.Tactic.Abel

/-!
On each chord, the detecting coordinate chosen at its direction works on
the entire segment. A scalar mean value theorem then controls the chord.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace DistinctPressure

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem scalar_chord {r : ℝ} (g : P → ℝ) (d : P → P →L[ℝ] ℝ)
    (hd : ∀ x, ‖x‖ < r → HasFDerivAt g (d x) x)
    (p q : P) (hp : ‖p‖ < r) (hq : ‖q‖ < r) :
    ∃ x, ‖x‖ < r ∧ d x (q - p) = g q - g p := by
  let L := fun t : ℝ => p + t • (q - p)
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖L t‖ < r := by
    have he : L t = (1 - t) • p + t • q := by
      unfold L
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    have h := convex_ball (0 : P) r (show p ∈ ball (0 : P) r by simpa using hp)
      (show q ∈ ball (0 : P) r by simpa using hq)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    simpa using h
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (g ∘ L) (d (L t) (q - p)) t := by
    apply (hd _ (hline t ht)).comp_hasDerivAt
    simpa [L] using (((hasDerivAt_id' t).smul_const (q - p)).const_add p)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (g ∘ L) (fun t => d (L t) (q - p))
    zero_lt_one (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  exact ⟨L t, hline _ (Ioo_subset_Icc_self ht), by simpa [L] using he⟩

/-- Uniform recognition by finitely many real-valued coordinates.
The derivative tests are required only at the central parameter. -/
theorem uniform_finite_observations {X : Type*} [TopologicalSpace X]
    [FiniteDimensional ℝ P] (K : Set X) (hk : IsCompact K)
    (F : ℕ → X → P → ℝ) (D : ℕ → X → P → P →L[ℝ] ℝ)
    {R : ℝ} (hr : 0 < R)
    (hd : ∀ j x, x ∈ K → ∀ p, ‖p‖ < R → HasFDerivAt (F j x) (D j x p) p)
    (hc : ∀ j x, x ∈ K → ∀ u : P, ContinuousAt
      (fun z : (X × P) × P => D j z.1.1 z.2 z.1.2) ((x,u),0))
    (hsep : ∀ x ∈ K, ∀ u : P, u ≠ 0 → ∃ j, D j x 0 u ≠ 0) :
    ∃ (n : ℕ) (r : ℝ), 0 < r ∧ ∀ x ∈ K, ∀ p q : P, ‖p‖ < r → ‖q‖ < r →
      ∃ j ≤ n, r * ‖q - p‖ ≤ ‖F j x q - F j x p‖ := by
  letI := FiniteDimensional.proper_real P
  let A := K ×ˢ sphere (0 : P) 1
  have hka : IsCompact A := hk.prod (isCompact_sphere _ _)
  let G := fun j (z : X × P) (p : P) => D j z.1 p z.2
  have hG (z : X × P) (hz : z ∈ A) : ∃ j, G j z 0 ≠ 0 := by
    have hu : ‖z.2‖ = 1 := by simpa [mem_sphere] using hz.2
    exact hsep z.1 hz.1 z.2 (norm_pos_iff.mp (hu.symm ▸ zero_lt_one))
  obtain ⟨n, δ, hδ, hu⟩ := uniform_coordinate_separation A hka G
    (fun j z hz => hc j z.1 hz.1 z.2) hG
  refine ⟨n, min R δ, lt_min hr hδ, ?_⟩
  intro x hx p q hp hq
  by_cases heq : q = p
  · exact ⟨0, Nat.zero_le _, by simp [heq]⟩
  have hne := sub_ne_zero.mpr heq
  let u : P := ‖q - p‖⁻¹ • (q - p)
  have hunit : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  obtain ⟨j, hj, hbound⟩ := hu (x,u) ⟨hx, by simpa [mem_sphere] using hunit⟩
  obtain ⟨z, hz, hm⟩ := scalar_chord (F j x) (D j x)
    (fun y hy => hd j x hx y (hy.trans_le (min_le_left _ _))) p q hp hq
  have hb : δ ≤ ‖D j x z u‖ := hbound z (hz.trans_le (min_le_right _ _))
  unfold u at hb
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), hm,
    ← div_eq_inv_mul] at hb
  exact ⟨j, hj, (le_div_iff₀ (norm_pos_iff.mpr hne)).mp ((min_le_right _ _).trans hb)⟩

end DistinctPressure
