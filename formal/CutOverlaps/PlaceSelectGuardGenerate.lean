import CutOverlaps.PlaceSelectGuardScaled

/-! The original constant-field proof only used connectivity to test
that a pair was distinct as germs. Keep that test on the large
domain, but perform the comparisons on any real invariant open set.
The latter can have many components. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

variable {p q : ℕ → List A} {R S a κ : ℝ} {i j : A}

theorem axis_constant
    (ho : IsOpen Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hS : 0 < S) (hroom : closedBall (0 : ℂ) S ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hj : φ j 0 ≠ 0)
    (he : ∀ n, (p n).length = (q n).length)
    (hne : ∀ᶠ n : ℕ in atTop, ¬ (AnalyticOverlaps.Field.word φ (p n)) =ᶠ[𝓝 0] (AnalyticOverlaps.Field.word φ (q n)))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) S,
      ‖AnalyticOverlaps.Field.word φ (q n) z - AnalyticOverlaps.Field.word φ (p n) z‖ ≤ κ ^ (p n).length * δ n) :
    ∃ (r : ℝ) (ℓ : ℕ), 0 < r ∧ 64 * r ≤ S ∧ 0 < ℓ ∧
      AnalyticOverlaps.Field.Realized φ p q (discrepancies Ω φ p q) Ω (closedBall 0 r) ℓ R := by
  have h₀ := hroom (mem_closedBall_self hS.le)
  have hdif : φ i 0 ≠ φ j 0 := by rw [hlin _ h₀, mul_zero]; exact hj.symm
  obtain ⟨r, d, hr, hrs, hd, hsep⟩ :=
    separated_disk hφ h₀ (show 0 < S / 64 by positivity) hdif
  have h₂ : closedBall (0 : ℂ) (2 * r) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith)).trans hroom
  obtain ⟨k, D, hb, hs⟩ := construct_blocks ho hΩ hφ hκ hl hlin ha ha' hr h₂ hd hsep
  refine ⟨r, k + 1, hr, by linarith, Nat.succ_pos _, ?_⟩
  apply original_translations ho hR hΩ hφ hκ hl hlin ha ha' hr
    ((closedBall_subset_closedBall (by linarith)).trans hroom)
    (isCompact_closedBall _ _) Subset.rfl (closedBall_subset_ball (by linarith))
    ball_subset_closedBall hb hs (twoWords_length k) he _ hδ
  · filter_upwards [hgap] with n hn z hz
    exact hn _ (closedBall_subset_closedBall (by linarith : 32 * r ≤ S) hz)
  · filter_upwards [hne] with n hn heq
    apply hn
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with z hz
    exact heq hz


theorem axis_family
    (ho : IsOpen Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hS : 0 < S) (hroom : closedBall (0 : ℂ) S ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hj : φ j 0 ≠ 0)
    (he : ∀ n, (p n).length = (q n).length)
    (hne : ∀ᶠ n : ℕ in atTop, ¬ (AnalyticOverlaps.Field.word φ (p n)) =ᶠ[𝓝 0] (AnalyticOverlaps.Field.word φ (q n)))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) S,
      ‖AnalyticOverlaps.Field.word φ (q n) z - AnalyticOverlaps.Field.word φ (p n) z‖ ≤ κ ^ (p n).length * δ n) :
    ∃ (r : ℝ) (ℓ : ℕ), 0 < r ∧ 64 * r ≤ S ∧ 0 < ℓ ∧
      CommonFamily Ω φ p q (discrepancies Ω φ p q) (closedBall 0 r) ℓ := by
  have hr : 0 < 2 * R := by positivity
  have hsub : Ω ⊆ closedBall 0 (2 * R) :=
    hΩ.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨r, l, hr', hs, hl', h⟩ :=
    axis_constant ho hr hsub hS hroom hφ hκ hl hlin ha ha' hj he hne hδ hgap
  exact ⟨r, l, hr', hs, hl', h.family ho hr (by simpa) hφ hκ hl⟩

theorem scale_words {J : Set ℂ} {E : MapSeq} {l : ℕ} {b : ℝ}
    (family : CommonFamily U φ p q E J l) (u : IsOpen U) (op : IsOpen Ω) (nz : b ≠ 0)
    (into : MapsTo (fun z : ℂ => b*z) Ω U) (eq : ∀ z ∈ Ω, AnalyticOverlaps.Field.word φ f z = (b:ℂ)*z)
    (w : List A) :
    inverseDerivative (AnalyticOverlaps.Field.word φ w) ∈ scaled b (attainable Ω φ op) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, raw⟩ := family
  exact (captures_attainable op).contains (transported (raw w) u op nz into eq)

end CutOverlaps.History.Sets.Shield
