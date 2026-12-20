import RealMultipliers.Maximum

/-! The endpoint rate is obtained from maximal derivatives, with constants
uniform over each compact set and a limit independent of the base point. -/
noncomputable section
open Filter Set Topology
namespace RealMultipliers

variable {ι : Type*} [Finite ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {x : ℂ} {s B : ℝ}

def DerivativeRate (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (q : ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, 0 < C ∧ ∀ w : List ι, ∀ y ∈ K,
    ‖deriv (word φ w) y‖ ≤ C * q ^ w.length

namespace Family
variable (F : Family Ω φ)
include F

theorem negative_slope (hx : x ∈ Ω) (hclose : ∀ n : ℕ, |logMax φ x n - n*s| ≤ B) :
    s < 0 := by
  obtain ⟨q, hq, hs, _, he⟩ := F.uniform_decay
  obtain ⟨C, _, hC⟩ := he {x} (singleton_subset_iff.mpr hx) isCompact_singleton
  have ht : Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hs).const_mul C
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (Real.exp_pos (-B))).exists
  obtain ⟨w, hw, hw'⟩ := F.maximizing x n
  have h1 := hC w x (mem_singleton _)
  rw [hw] at h1
  have h2 : Real.exp (logMax φ x n) < Real.exp (-B) := by
    rw [← hw', score, Real.exp_log (norm_pos_iff.mpr (F.word_regular w hx))]
    exact h1.trans_lt hn
  have h3 := Real.exp_lt_exp.mp h2
  by_contra! h
  have h4 : 0 ≤ (n : ℝ)*s := by positivity
  linarith [(abs_le.mp (hclose n)).1]

theorem endpoint_derivatives (hx : x ∈ Ω)
    (hclose : ∀ n : ℕ, |logMax φ x n - n*s| ≤ B) :
    DerivativeRate Ω φ (Real.exp s) := by
  intro K hsub hK
  obtain ⟨A, _, he⟩ := F.log_oscillation (hK.insert x) (insert_subset hx hsub)
  refine ⟨Real.exp (A+B), Real.exp_pos _, fun w y hy => ?_⟩
  have h1 := (he y (mem_insert_of_mem _ hy) x (mem_insert _ _) w).log_norm
    (F.word_regular _ hx)
  have h2 : score φ y w ≤ A+B+w.length*s := by
    change |score φ y w - score φ x w| ≤ A at h1
    linarith [(abs_le.mp h1).2, score_le φ x w, (abs_le.mp (hclose w.length)).2]
  have h3 := Real.exp_le_exp.mpr h2
  rw [score, Real.exp_log (norm_pos_iff.mpr (F.word_regular w (hsub hy))),
    Real.exp_add, Real.exp_nat_mul] at h3
  exact h3

theorem base_independent (hx : x ∈ Ω)
    (hclose : ∀ n : ℕ, |logMax φ x n - n*s| ≤ B) {y : ℂ} (hy : y ∈ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |logMax φ y n - n*s| ≤ C := by
  obtain ⟨A, ha⟩ := F.gap_pair hx hy
  have he : ∀ w, |score φ x w - score φ y w| ≤ A :=
    fun w => (ha w).log_norm (F.word_regular w hy)
  refine ⟨|A+B| + 1, by positivity, fun n => ?_⟩
  apply le_trans (b := A+B) _ ((le_abs_self _).trans (lt_add_one _).le)
  obtain ⟨u, hu, eu⟩ := F.maximizing x n
  obtain ⟨v, hv, ev⟩ := F.maximizing y n
  have h1 := score_le φ y u
  have h2 := score_le φ x v
  rw [hu] at h1
  rw [hv] at h2
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (he u), abs_le.mp (he v), abs_le.mp (hclose n)]

theorem growth_endpoint :
    ∃ α : ℝ, 0 < α ∧ DerivativeRate Ω φ (Real.exp (-α)) ∧
      ∀ x ∈ Ω, (∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, |logMax φ x n + n*α| ≤ B) ∧
        Tendsto (fun n : ℕ => logMax φ x n / n) atTop (𝓝 (-α)) := by
  obtain ⟨x, hx⟩ := F.domain.conn.nonempty
  obtain ⟨B, _, hb⟩ := F.defect hx
  obtain ⟨s, hclose, _⟩ := hb.slope
  refine ⟨-s, neg_pos.mpr (F.negative_slope hx hclose), ?_, fun y hy => ?_⟩
  · rw [neg_neg]
    exact F.endpoint_derivatives hx hclose
  obtain ⟨A, hA, he⟩ := F.base_independent hx hclose hy
  constructor
  · exact ⟨A, hA, fun n => by simpa only [mul_neg, ← sub_eq_add_neg] using he n⟩
  · rw [neg_neg]
    have ht : Tendsto (fun n : ℕ => A / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Real.dist_eq, div_sub' hn'.ne', abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (he n) hn'.le

end Family
end RealMultipliers
