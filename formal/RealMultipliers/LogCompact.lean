import RealMultipliers.LogGap

/-! Uniform logarithmic comparisons for all products on a compact set. -/
noncomputable section
open Filter Set Topology Metric
namespace RealMultipliers

variable {ι : Type*} [Finite ι] {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {x y z : ℂ}

def UniformGap (φ : ι → ℂ → ℂ) (x y : ℂ) (A : ℝ) : Prop :=
  ∀ w : List ι, LogGap (deriv (word φ w) x) (deriv (word φ w) y) A

namespace Family
variable (F : Family Ω φ)
include F

theorem local_gap (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x ∈ K, ∀ y ∈ Ω, dist y x ≤ δ →
      UniformGap φ x y (C * dist y x) := by
  obtain ⟨η, L, hη, hL, he⟩ := F.relative_derivatives hK hsub
  obtain ⟨r, hr, hlog⟩ := LogGap.local_bound
  refine ⟨min η (r / L), 2*L, by positivity, by positivity, ?_⟩
  intro x hx y hy hd w
  have hl := he w x hx y (hd.trans (min_le_left _ _))
  have hc := (le_div_iff₀ hL).mp (hd.trans (min_le_right _ _))
  rw [mul_comm] at hc
  have hnx := F.word_regular w (hsub hx)
  have hny := F.word_regular w hy
  apply LogGap.symm
  refine ⟨_, ?_, (hlog _ (hl.trans hc)).trans ?_⟩
  · rw [Complex.exp_log (div_ne_zero hny hnx), div_mul_cancel₀ _ hnx]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)

theorem gap_nearby (hx : x ∈ Ω) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, UniformGap φ x y C := by
  obtain ⟨δ, C, hδ, hC, he⟩ := F.local_gap (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr hx)
  refine ⟨C * δ, ?_⟩
  filter_upwards [F.domain.op.eventually_mem hx, closedBall_mem_nhds x hδ] with y hy hd
  exact fun w => (he _ (mem_singleton x) _ hy hd w).mono
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hd) hC.le)

theorem gap_pair (hx : x ∈ Ω) (hy : y ∈ Ω) : ∃ C : ℝ, UniformGap φ x y C := by
  let V := {z | z ∈ Ω ∧ ∃ C : ℝ, UniformGap φ x z C}
  have hopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, C, hC⟩
    obtain ⟨B, hB⟩ := F.gap_nearby hz
    filter_upwards [F.domain.op.eventually_mem hz, hB] with w hw hw'
    exact ⟨hw, C+B, fun u => (hC u).trans (hw' u)⟩
  have hcl : closure V ∩ Ω ⊆ V := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨B, hB⟩ := F.gap_nearby hz'
    obtain ⟨_, ⟨_, C, hC⟩, hw⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually hB).exists
    exact ⟨hz', C+B, fun u => (hC u).trans (hw u).symm⟩
  have hbase : (Ω ∩ V).Nonempty := ⟨x, hx, hx, 0, fun _ => LogGap.refl _⟩
  exact (F.domain.conn.isPreconnected.subset_of_closure_inter_subset hopen hbase hcl hy).2

theorem log_oscillation (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ K, ∀ y ∈ K, UniformGap φ x y A := by
  obtain ⟨p, hp⟩ := F.domain.conn.nonempty
  have hu : ∃ C : ℝ, ∀ x ∈ K, UniformGap φ p x C := by
    refine hK.induction_on (p := fun J => ∃ C : ℝ, ∀ x ∈ J, UniformGap φ p x C)
      ⟨0, fun _ hx => hx.elim⟩ ?_ ?_ ?_
    · rintro _ _ hst ⟨C, hC⟩
      exact ⟨C, fun z hz => hC z (hst hz)⟩
    · rintro _ _ ⟨C, hC⟩ ⟨B, hB⟩
      refine ⟨max C B, fun z hz w => ?_⟩
      exact hz.elim (fun h => (hC z h w).mono (le_max_left _ _))
        (fun h => (hB z h w).mono (le_max_right _ _))
    · intro z hz
      obtain ⟨C, hC⟩ := F.gap_pair hp (hsub hz)
      obtain ⟨B, hB⟩ := F.gap_nearby (hsub hz)
      exact ⟨{w | UniformGap φ z w B}, mem_nhdsWithin_of_mem_nhds hB, C+B,
        fun _ hw u => (hC u).trans (hw u)⟩
  obtain ⟨C, hC⟩ := hu
  exact ⟨|C+C|+1, by positivity, fun x hx y hy w =>
    ((hC x hx w).symm.trans (hC y hy w)).mono ((le_abs_self _).trans (lt_add_one _).le)⟩

theorem log_lipschitz (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ K, ∀ y ∈ K, UniformGap φ x y (A * dist x y) := by
  obtain ⟨δ, C, hδ, hC, he⟩ := F.local_gap hK hsub
  obtain ⟨B, hB, hb⟩ := F.log_oscillation hK hsub
  refine ⟨max C (B/δ), by positivity, fun x hx y hy w => ?_⟩
  rw [dist_comm]
  by_cases h : dist y x ≤ δ
  · exact (he x hx y (hsub hy) h w).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · apply (hb x hx y hy w).mono
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    exact (div_mul_cancel₀ B hδ.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity))

end Family
end RealMultipliers
