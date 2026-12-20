import AnalyticOverlaps.FieldBudget

/-!
# A constant infinitesimal translation on a fixed disk

Starting with arbitrary sequences of comparison pairs, a single
linear length multiplier and binary words of logarithmic length
produce actual inverse branches on both sides. The two Taylor
quotients converge uniformly with the same signed step.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

abbrev MapSeq := ℕ → ℂ → ℂ

/-- The signs of the real steps are unrestricted. The reverse
comparison has the opposite sign. -/
structure Translations (P Q W G U V : MapSeq) (R : ℝ) : Prop where
  estimates : ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧ ∀ᶠ j : ℕ in atTop,
    InversePair (P j ∘ G j) (Q j ∘ G j) (U j) (V j) R (θ j) (step (G j) (W j))
  nondegenerate : ∀ᶠ j : ℕ in atTop,
    deriv (G j) 0 ≠ 0 ∧ W j (G j 0) ≠ 0 ∧
      step (G j) (W j) ≠ 0 ∧ (step (G j) (W j)).im = 0
  small : Tendsto (fun j => step (G j) (W j)) atTop (𝓝 0)
  ratio : TendstoUniformlyOn (fun j z => W j (G j z) / W j (G j 0))
    (fun _ => 1) atTop (closedBall 0 (2 * R))
  slope : TendstoUniformlyOn (fun j z => deriv (G j) z / deriv (G j) 0)
    (fun _ => 1) atTop (closedBall 0 (2 * R))
  forward : TendstoUniformlyOn (fun j z => (U j z - z) / step (G j) (W j))
    (fun _ => 1) atTop (closedBall 0 R)
  backward : TendstoUniformlyOn (fun j z => (V j z - z) / (-step (G j) (W j)))
    (fun _ => 1) atTop (closedBall 0 R)

variable {P Q W G U V : MapSeq} {R : ℝ} {θ : ℕ → ℝ} {m : ℕ → ℕ}

lemma ratio_tendsto {F : MapSeq} {S : Set ℂ}
    (hθ : Tendsto θ atTop (𝓝 0))
    (h : ∀ᶠ j : ℕ in atTop, ∀ z ∈ S, ‖F j z - 1‖ ≤ θ j) :
    TendstoUniformlyOn F (fun _ => 1) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h, hθ.eventually (gt_mem_nhds hε)] with j hj ht z hz
  rw [dist_comm, dist_eq_norm]
  exact (hj z hz).trans_lt ht

theorem translations_of_estimates (hm : Tendsto m atTop atTop) (hθ : Tendsto θ atTop (𝓝 0))
    (h : ∀ᶠ j : ℕ in atTop, ConstantStep (P j) (Q j) (W j) (G j) (U j) (V j) R (θ j) (m j)) :
    Translations P Q W G U V R := by
  have ht : Tendsto (fun j => 9 * θ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hθ.const_mul 9
  refine ⟨⟨θ, hθ, h.mono fun _ hj => hj.pair⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.mono fun _ hj => ⟨hj.zoom.scale, hj.nonzero, hj.step_ne, hj.real⟩
  · have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).comp hm
    exact squeeze_zero_norm' (h.mono fun _ hj => hj.decay) hpow
  · exact ratio_tendsto hθ (h.mono fun _ hj => hj.ratio)
  · exact ratio_tendsto hθ (h.mono fun _ hj => hj.zoom.slope)
  · exact ratio_tendsto ht (h.mono fun _ hj => hj.pair.relative)
  · exact ratio_tendsto ht (h.mono fun _ hj => hj.pair.relativeRev)

variable {Ω J : Set ℂ} {B : Bool → ℂ → ℂ} {σ d D ρ r q a : ℝ} {n : ℕ → ℕ}

/-- One comparison pair for each index. The budget need not increase
monotonically. Every inverse and every normalized limit is on an
index-independent disk, whose radius can be prescribed in advance. -/
theorem constant_translation (hB : Blocks B Ω σ ρ D) (hS : Separated B J σ d)
    (hR : 0 < R) (hr : 0 < r) (hroom : ∀ x ∈ J, closedBall x r ⊆ Ω)
    (ha : 0 < |a|) (ha' : |a| < 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hn : Tendsto n atTop atTop)
    (hb : ∀ᶠ j : ℕ in atTop, Budget (P j) (Q j) (W j) Ω J d q (n j)) :
    ∃ (k : ℕ) (w : ∀ j, Fin (depth (n j)) → Bool) (U V : MapSeq), 0 < k ∧
      Translations P Q W (fun j => zoomWord B (a ^ k) (depth (n j)) (w j)) U V R := by
  obtain ⟨k, hk, he, hchoice⟩ := uniform_choice hB hS hR hr hroom ha ha' hq hq'
  let m := fun j => depth (n j)
  let E := zoomError (|a| ^ k) σ d R D
  let H := fun j (w : Fin (m j) → Bool) (u v : ℂ → ℂ) =>
    ConstantStep (P j) (Q j) (W j) (zoomWord B (a ^ k) (m j) w) u v R (E (m j)) (m j)
  have hm : Tendsto m atTop atTop := depth_tendsto.comp hn
  have h : ∀ᶠ j : ℕ in atTop, ∃ w u v, H j w u v := by
    filter_upwards [hb, hn.eventually (eventually_ge_atTop 64), hm.eventually hchoice]
      with j hj h64 ht
    exact ht _ _ _ (hj.controlled hq hq'.le h64)
  have htotal (j : ℕ) : ∃ w u v, (∃ w' u' v', H j w' u' v') → H j w u v := by
    by_cases hx : ∃ w u v, H j w u v
    · obtain ⟨w, u, v, hp⟩ := hx
      exact ⟨w, u, v, fun _ => hp⟩
    · exact ⟨fun _ => false, id, id, fun t => (hx t).elim⟩
  choose w U V hw using htotal
  exact ⟨k, w, U, V, hk, translations_of_estimates hm (he.comp hm)
    (h.mono fun j hj => hw j hj)⟩

end AnalyticOverlaps.Field
