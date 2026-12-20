import HolomorphicOverlaps.PlaneSample

/-!
# Passing from the selected finite words to the two analytic profiles
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ : ℂ} {r M σ d R C : ℝ} {v : Bool → List ι}
  {p q : ℕ → List ι} {u θ η : ℕ → ℝ} {P Q : MapSeq} {c δ : ℕ → ℂ}

lemma profiles_of_samples
    (h : ∀ᶠ j in atTop, Sample Ω φ (p j) (q j) (P j) (Q j) (c j) (δ j) R (θ j) (η j))
    (hθ : Tendsto θ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0)) :
    Profiles (ball 0 (2 * R)) P Q c δ := by
  refine ⟨isOpen_ball, ?_, h.mono fun _ hj => ⟨hj.positive.scale, hj.nonzero⟩,
    squeeze_zero_norm' (h.mono fun _ hj => hj.small) hη, ?_, ?_⟩
  · exact h.mono fun _ hj =>
      ⟨hj.positive.analytic.mono ball_subset_closedBall, hj.analytic.mono ball_subset_closedBall⟩
  · intro J _ hj
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [h, hθ.eventually (gt_mem_nhds he)] with j hs ht z hz
    rw [dist_comm, dist_eq_norm]
    exact (hs.positive.slope _ (ball_subset_closedBall (hj hz))).trans_lt ht
  intro J _ hj
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [h, hθ.eventually (gt_mem_nhds he)] with j hs ht z hz
  rw [dist_comm, dist_eq_norm]
  exact (hs.displacement _ (ball_subset_closedBall (hj hz))).trans_lt ht

theorem Selection.profiles (s : Selection Ω K φ v r σ d) (h : Chart Ω φ f μ)
    (hk : Anchor Ω K φ) (hM : 1 ≤ M) (hb : Ω ⊆ closedBall 0 M)
    (hf : FastOn φ p q K C u) (hR : 0 < R) :
    ∃ (g : ℕ → List ι) (P Q : MapSeq) (c δ : ℕ → ℂ), Profiles (ball 0 (2 * R)) P Q c δ ∧
      ∀ᶠ j in atTop, EqOn (P j) (word φ (g j ++ p j)) Ω ∧
        EqOn (Q j) (word φ (g j ++ q j)) Ω := by
  have hr := s.radius
  have hp : 0 < M := by linarith
  obtain ⟨U, hu⟩ := scale_room r σ d (by positivity : 0 < 2 * M / r) hR
  obtain ⟨a, m, ha, ha', hm, hb'⟩ := s.marked h hk hM hb hf
  obtain ⟨k, t, _, ht, he⟩ := error_scale h.nonzero h.shrink s.separated.positive
    s.separated.small s.separated.distinct hr hu.positive ha ha'
  let Good (j : ℕ) := Marked (patch K r) (gap φ M (p j) (q j)) r σ d a (p j).length (m j) ∧
    Ready σ d U r 0 (‖μ‖ ^ k) a (t (m j)) (m j)
  let err := fun j => 2 * M * (1/2 : ℝ) ^ m j
  have hall (j : ℕ) : ∃ (g : List ι) (P Q : ℂ → ℂ) (c δ : ℂ), Good j →
      Sample Ω φ (g ++ p j) (g ++ q j) P Q c δ R (t (m j)) (err j) := by
    by_cases hj : Good j
    · obtain ⟨g, P, Q, c, δ, hv⟩ := s.sample h hk hM hb hu _ _ hj.1 hj.2
      exact ⟨g, P, Q, c, δ, fun _ => hv⟩
    exact ⟨[], id, id, 0, 0, fun hv => (hj hv).elim⟩
  choose g P Q c δ hsample using hall
  have hg : ∀ᶠ j in atTop, Good j := hb'.and (hm.eventually he)
  have hs := hg.mono fun j hj => hsample j hj
  have hη : Tendsto err atTop (𝓝 0) := by
    have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
    simpa [err, Function.comp_def] using (ht'.comp hm).const_mul (2 * M)
  exact ⟨g, P, Q, c, δ, profiles_of_samples hs (ht.comp hm) hη,
    hs.mono fun _ hj => ⟨hj.first, hj.second⟩⟩

end HolomorphicOverlaps
