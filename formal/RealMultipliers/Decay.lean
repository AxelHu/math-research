import RealMultipliers.Dilation

/-! From uniform derivative decay on balls to uniform oscillation on compact sets. -/
noncomputable section
open Filter Set Topology Function Metric
namespace RealMultipliers

def PairBound (Ω : Set ℂ) (r : ℝ) (x y : ℂ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (g : ℂ → ℂ), AnalyticOnNhd ℂ g Ω → Dilatable Ω r n g →
    dist (g x) (g y) ≤ C * (r⁻¹) ^ n

variable {Ω K : Set ℂ} {r C B : ℝ} {x y z : ℂ}

namespace PairBound
theorem symm (h : PairBound Ω r x y C) : PairBound Ω r y x C := by
  intro n g hg hd
  rw [dist_comm]
  exact h n g hg hd

theorem trans (h : PairBound Ω r x y C) (h' : PairBound Ω r y z B) :
    PairBound Ω r x z (C+B) := by
  intro n g hg hd
  rw [add_mul]
  exact (dist_triangle _ (g y) _).trans (add_le_add (h n g hg hd) (h' n g hg hd))

theorem mono (h : PairBound Ω r x y C) (hr : 1 < r) (hle : C ≤ B) :
    PairBound Ω r x y B := by
  intro n g hg hd
  have hp : 0 < r := zero_lt_one.trans hr
  exact (h n g hg hd).trans (mul_le_mul_of_nonneg_right hle (by positivity))

theorem nearby (D : Domain Ω) (hr : 1 < r) (hx : x ∈ Ω) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, PairBound Ω r x y C := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp D.bounded
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (D.op.mem_nhds hx)
  have hM0 := (norm_nonneg _).trans (hM x hx)
  have hr0 := zero_lt_one.trans hr
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  have hball : ∀ z ∈ ball x d, ball z d ⊆ Ω := by
    intro z hz
    exact (Metric.ball_subset_ball' (show d + dist z x ≤ δ by
      have := mem_ball.mp hz
      unfold d at *
      linarith)).trans hsub
  refine ⟨(M + M) / d * d, ?_⟩
  filter_upwards [ball_mem_nhds x hd] with y hy
  intro n g hg he
  have hl := (convex_ball x d).norm_image_sub_le_of_norm_deriv_le
    (f := g) (𝕜 := ℂ)
    (fun z hz => (hg _ (hball _ hz (mem_ball_self hd))).differentiableAt)
    (fun z hz => he.estimate hr hM hd (hball z hz)) hy (mem_ball_self hd)
  rw [dist_eq_norm]
  apply hl.trans
  rw [mul_right_comm ((M + M) / d) d]
  have hxy : ‖x - y‖ ≤ d := by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hy).le
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

theorem exists_pair (D : Domain Ω) (hr : 1 < r) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∃ C : ℝ, PairBound Ω r x y C := by
  let V := {z | z ∈ Ω ∧ ∃ C : ℝ, PairBound Ω r x z C}
  have hopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, C, hC⟩
    obtain ⟨B, hB⟩ := nearby D hr hz
    filter_upwards [D.op.eventually_mem hz, hB] with w hw hw'
    exact ⟨hw, C+B, hC.trans hw'⟩
  have hcl : closure V ∩ Ω ⊆ V := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨B, hB⟩ := nearby D hr hz'
    obtain ⟨w, ⟨_, C, hC⟩, hw⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually hB).exists
    exact ⟨hz', C+B, hC.trans hw.symm⟩
  have hbase : (Ω ∩ V).Nonempty := ⟨x, hx, hx, 0, by
    intro n g _ _
    simp⟩
  exact (D.conn.isPreconnected.subset_of_closure_inter_subset hopen hbase hcl hy).2

theorem compact (D : Domain Ω) (hr : 1 < r) (hK : IsCompact K) (hsub : K ⊆ Ω) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, PairBound Ω r x y C := by
  obtain ⟨p, hp⟩ := D.conn.nonempty
  have hunif : ∃ C : ℝ, ∀ z ∈ K, PairBound Ω r p z C := by
    refine hK.induction_on (p := fun U => ∃ C : ℝ, ∀ z ∈ U, PairBound Ω r p z C)
      ⟨0, fun _ hz => hz.elim⟩ ?_ ?_ ?_
    · rintro _ _ hst ⟨C, hC⟩
      exact ⟨C, fun z hz => hC z (hst hz)⟩
    · rintro _ _ ⟨C, hC⟩ ⟨B, hB⟩
      refine ⟨max C B, fun z hz => ?_⟩
      exact hz.elim (fun h => (hC z h).mono hr (le_max_left _ _))
        (fun h => (hB z h).mono hr (le_max_right _ _))
    · intro z hz
      obtain ⟨C, hC⟩ := exists_pair D hr hp (hsub hz)
      obtain ⟨B, hB⟩ := nearby D hr (hsub hz)
      exact ⟨{w | PairBound Ω r z w B}, mem_nhdsWithin_of_mem_nhds hB, C+B,
        fun _ hw => hC.trans hw⟩
  obtain ⟨C, hC⟩ := hunif
  exact ⟨C+C, fun x hx y hy => (hC x hx).symm.trans (hC y hy)⟩

end PairBound
end RealMultipliers
