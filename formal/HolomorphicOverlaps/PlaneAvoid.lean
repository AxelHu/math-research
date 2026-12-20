import HolomorphicOverlaps.PlaneOuter

/-!
# Selecting a cylinder away from the listed zeros

All estimates are made on one disk about zero. The observation and
the selected center both belong to the same restricted compact set.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω K : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ u : ℂ} {r M σ d R U L a θ : ℝ} {v : Bool → List ι} {m N : ℕ}
  {W : ℂ → ℂ}

theorem Selection.avoid (s : Selection Ω K φ v r σ d)
    (hw : AnalyticOnNhd ℂ W Ω) (hm : Marked (patch K r) W r σ d a N m)
    (hu : ScaleRoom r σ d (2 * M / r) R U) (hl : 0 < L)
    (ht : Ready σ d U r 0 L a θ m) :
    ∃ w : Fin m → Bool, let x := word φ (binaryList v m w) 0
      x ∈ patch K r ∧ W x ≠ 0 ∧ ∀ y ∈ closedBall x (4 * U * L^m),
        ‖W y / W x - 1‖ ≤ θ := by
  let ε := d * σ^m / 4
  let ρ := 4 * U * L^m
  have hs := s.separated.positive
  have hd := s.separated.distinct
  have hr := s.radius
  have hp := hu.positive
  have he : 0 < ε := by unfold ε; positivity
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hed : ε ≤ d := by
    unfold ε
    linarith [mul_le_of_le_one_right hd.le (pow_le_one₀ hs.le s.separated.small (n := m))]
  obtain ⟨Z, hZ, hz⟩ := hm.zeros
  obtain ⟨w, hsafe⟩ := s.separated.avoid Z hZ
  rw [← word_binaryList φ] at hsafe
  let x := word φ (binaryList v m w) 0
  have hx : x ∈ patch K r := by
    rw [show x = word φ (binaryList v m w) 0 from rfl, word_binaryList]
    exact s.separated.maps_binary w s.separated.origin
  have hin (z : ℂ) (hz' : z ∈ closedBall x ρ) : ‖z‖ ≤ 2 * r := by
    rw [← dist_zero_right]
    have ht' : ρ ≤ r := ht.room
    linarith [dist_triangle z x 0, mem_closedBall.mp hz', mem_closedBall.mp hx.2]
  have hc (z : ℂ) (hy : z ∈ closedBall x ρ) :=
    hz ε he hed z (hin z hy) (hsafe z (closedBall_subset_closedBall ht.separation hy))
  have hn := (hc x (mem_closedBall_self hρ)).1
  have hk : closedBall x ρ ⊆ Ω := by
    intro z hy
    exact s.sub (mem_closedBall_zero_iff.mpr (by linarith [hin z hy]))
  have hlog : LogControl W x ρ ((2 : ℝ)^m / ε) :=
    ⟨hρ, by positivity, hw.mono hk, fun z hy => (hc z hy).2⟩
  exact ⟨w, hx, hn, fun _ hy => hlog.relative ht.variation (by linarith [ht.small]) hn hy⟩

lemma central_bound {x y : ℂ} (hs : 0 < σ) (hl : 0 < L)
    (hτ : ‖x‖ ≤ σ^N * a^(m*m)) (hy : σ^N * σ^m ≤ ‖y‖) (he : ‖u‖ = L^m)
    (ht : Ready σ d U r 0 L a θ m) (hM : 1 ≤ M) :
    ‖((2 * M : ℝ) : ℂ) * x / (y * u)‖ ≤ 2 * M * (1/2 : ℝ)^m := by
  have hpos : 0 < 2 * M := by linarith
  have hyv := lt_of_lt_of_le (by positivity : 0 < σ^N * σ^m) hy
  rw [norm_div, norm_mul, norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * M * (σ^N * ((1/2 : ℝ)^m * (σ * L)^m)) :=
      mul_le_mul_of_nonneg_left (hτ.trans
        (mul_le_mul_of_nonneg_left ht.decay (by positivity))) hpos.le
    _ = 2 * M * (1/2 : ℝ)^m * (σ^N * σ^m * L^m) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

end HolomorphicOverlaps
