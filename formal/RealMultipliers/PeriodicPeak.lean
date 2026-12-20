import RealMultipliers.Diameter

/-! The intrinsic exponent is defined with periodic data. The envelope from
base-point derivatives and the periodic maximum have the same slope. -/
noncomputable section
open Filter Set Topology
namespace RealMultipliers

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {α : ℝ}

def multiplierValues (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (n : ℕ) : Set ℝ :=
  {a | ∃ w : List ι, w.length = n ∧ ∃ p ∈ Ω, word φ w p = p ∧ ‖deriv (word φ w) p‖ = a}

def multiplierMax (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (n : ℕ) : ℝ :=
  sSup (multiplierValues Ω φ n)

namespace Family
variable (F : Family Ω φ)
include F

theorem fixed_for_lists : ∃ p : List ι → ℂ, ∀ w, p w ∈ Ω ∧ word φ w (p w) = p w := by
  have h : ∀ w, ∃ p ∈ Ω, word φ w p = p := by
    intro w
    by_cases hw : w = []
    · obtain ⟨z, hz⟩ := F.domain.conn.nonempty
      subst w
      exact ⟨z, hz, rfl⟩
    · exact (F.embeds w hw).fixed_exists F.domain
  exact Classical.axiomOfChoice h

theorem compact_values [Finite ι] (n : ℕ) : IsCompact (multiplierValues Ω φ n) := by
  obtain ⟨p, hp⟩ := F.fixed_for_lists
  let value := fun a : Fin n → ι => ‖deriv (word φ (List.ofFn a)) (p (List.ofFn a))‖
  have he : multiplierValues Ω φ n = range value := by
    ext b
    constructor
    · rintro ⟨w, rfl, z, hz, he, rfl⟩
      refine ⟨w.get, ?_⟩
      unfold value
      rw [List.ofFn_get]
      by_cases hw : w = []
      · subst w
        simp [word]
      · have hu := (F.embeds w hw).unique_fixed F.domain
        rw [hu.unique (hp w) ⟨hz, he⟩]
    · rintro ⟨a, rfl⟩
      exact ⟨_, List.length_ofFn (f := a), _, (hp _).1, (hp _).2, rfl⟩
  rw [he]
  exact (finite_range _).isCompact

theorem peak_attained [Finite ι] (n : ℕ) :
    ∃ w : List ι, w.length = n ∧ ∃ p ∈ Ω, word φ w p = p ∧
      ‖deriv (word φ w) p‖ = multiplierMax Ω φ n := by
  obtain ⟨p, hp⟩ := F.fixed_for_lists
  obtain ⟨x, hx⟩ := F.domain.conn.nonempty
  obtain ⟨i, _⟩ := F.moves _ hx
  let w := List.replicate n i
  have hn : (multiplierValues Ω φ n).Nonempty :=
    ⟨_, w, List.length_replicate, _, (hp w).1, (hp w).2, rfl⟩
  have hc := F.compact_values n
  obtain ⟨a, ha, hmax⟩ := hc.exists_isMaxOn hn continuousOn_id
  have he : a = multiplierMax Ω φ n := le_antisymm (le_csSup hc.bddAbove ha)
    (csSup_le hn (fun _ hb => hmax hb))
  rw [← he]
  exact ha

theorem peak_comparison [Finite ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ x ∈ core Ω φ,
      |Real.log (multiplierMax Ω φ n) - logMax φ x n| ≤ C := by
  obtain ⟨C, hc, he⟩ := F.log_oscillation F.core_compact F.core_subset
  refine ⟨C, hc, fun n hn x hx => ?_⟩
  obtain ⟨u, hu, p, hp, hf, hu'⟩ := F.peak_attained n
  obtain ⟨v, hv, hv'⟩ := F.maximizing x n
  have hne : u ≠ [] := by intro h; rw [h, List.length_nil] at hu; omega
  have hne' : v ≠ [] := by intro h; rw [h, List.length_nil] at hv; omega
  obtain ⟨z, hz, hf'⟩ := (F.embeds v hne').fixed_exists F.domain
  have hcp : p ∈ core Ω φ := hf ▸ F.maps_core ⟨u, hne, rfl⟩ hp
  have hcz : z ∈ core Ω φ := hf' ▸ F.maps_core ⟨v, hne', rfl⟩ hz
  have h1 : |score φ p u - score φ x u| ≤ C :=
    (he p hcp x hx u).log_norm (F.word_regular _ (F.core_subset hx))
  have h2 : |score φ z v - score φ x v| ≤ C :=
    (he z hcz x hx v).log_norm (F.word_regular _ (F.core_subset hx))
  have h3 := score_le φ x u
  rw [hu] at h3
  have h4 : score φ z v ≤ Real.log (multiplierMax Ω φ n) := by
    apply Real.log_le_log (norm_pos_iff.mpr (F.word_regular v hz))
    exact le_csSup (F.compact_values n).bddAbove ⟨v, hv, z, hz, hf', rfl⟩
  have h5 : score φ p u = Real.log (multiplierMax Ω φ n) := congrArg Real.log hu'
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]

theorem intrinsic_limit [Finite ι] (hbase : ∀ x ∈ Ω,
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, |logMax φ x n + n*α| ≤ B) :
    Tendsto (fun n : ℕ => -(Real.log (multiplierMax Ω φ n) / n)) atTop (𝓝 α) := by
  obtain ⟨x, hx⟩ := F.core_nonempty
  obtain ⟨C, _, he⟩ := F.peak_comparison
  obtain ⟨B, _, hb⟩ := hbase x (F.core_subset hx)
  have ht : Tendsto (fun n : ℕ => (C+B) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, ← neg_div, div_sub' hn'.ne', abs_div, abs_of_pos hn']
  apply div_le_div_of_nonneg_right _ hn'.le
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (he n hn x hx), abs_le.mp (hb n)]

end Family
end RealMultipliers
