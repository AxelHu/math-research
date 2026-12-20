import RealMultipliers.Speed

/-! Whenever the cap is attained locally, the corresponding letter has
constant derivative and every periodic maximum is an exact power. -/

noncomputable section
open Set Topology Filter
namespace RealMultipliers

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {r : ℝ}

theorem Family.repeat_optimal (F : Family Ω φ) (i : ι)
    (hi : ∀ z ∈ Ω, ‖deriv (φ i) z‖ = r) (n : ℕ) :
    r^n ∈ multiplierValues Ω φ n := by
  obtain ⟨p, hp, he⟩ := (F.letter i).fixed_exists F.domain
  have h : ∀ m : ℕ, word φ (List.replicate m i) p = p ∧
      ‖deriv (word φ (List.replicate m i)) p‖ = r^m := by
    intro m
    induction m with
    | zero => simp [word]
    | succ m ih =>
      rw [List.replicate_succ]
      constructor
      · rw [word, Function.comp_apply, ih.1, he]
      · have hd := F.append_deriv [i] (List.replicate m i) hp
        change deriv (word φ (i :: List.replicate m i)) p =
          deriv (φ i) (word φ (List.replicate m i) p) * deriv (word φ (List.replicate m i)) p
          at hd
        rw [hd, ih.1, norm_mul, hi _ hp, ih.2, pow_succ']
  exact ⟨List.replicate n i, List.length_replicate, p, hp, h n⟩

theorem Family.derivative_cap (F : Family Ω φ) (hr : 0 < r) (hc : LocalCap Ω φ r)
    (w : List ι) {p : ℂ} (hp : p ∈ core Ω φ) : ‖deriv (word φ w) p‖ ≤ r ^ w.length := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    have hd := F.append_deriv [i] w (F.core_subset hp)
    change deriv (word φ (i::w)) p = deriv (φ i) (word φ w p) * deriv (word φ w) p at hd
    rw [hd, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hc i _ (F.core_stable w hp)).self_of_nhds ih (norm_nonneg _) hr.le

theorem Family.exact_peak [Finite ι] (F : Family Ω φ) (hr : 0 < r)
    (hc : LocalCap Ω φ r) (i : ι) {x : ℂ} (hx : x ∈ Ω)
    (he : ∀ᶠ y in 𝓝 x, ‖deriv (φ i) y‖ ≤ r) (hx' : ‖deriv (φ i) x‖ = r)
    (n : ℕ) : multiplierMax Ω φ n = r ^ n := by
  have ha := F.at_cap i hx he hx'
  have hi : ∀ z ∈ Ω, ‖deriv (φ i) z‖ = r := fun _ hz => (congrArg norm (ha _ hz)).trans hx'
  apply le_antisymm
  · obtain ⟨w, hw, p, hp, hf, ht⟩ := F.peak_attained n
    rw [← ht, ← hw]
    by_cases h : w = []
    · subst w; simp [word]
    · have hc' : p ∈ core Ω φ := hf ▸ F.maps_core ⟨w, h, rfl⟩ hp
      exact F.derivative_cap hr hc w hc'
  · exact le_csSup (F.compact_values n).bddAbove (F.repeat_optimal i hi n)

theorem Family.local_critical [Finite ι] (F : Family Ω φ) (hr : 0 < r) (hs : r < 1)
    (hc : LocalCap Ω φ r) (i : ι) {x : ℂ} (hx : x ∈ Ω)
    (he : ∀ᶠ y in 𝓝 x, ‖deriv (φ i) y‖ ≤ r) (hx' : ‖deriv (φ i) x‖ = r) :
    Critical Ω φ (-Real.log r) := by
  refine ⟨neg_pos.mpr (Real.log_neg hr hs), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [F.exact_peak hr hc i hx he hx', Real.log_pow]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

end RealMultipliers
