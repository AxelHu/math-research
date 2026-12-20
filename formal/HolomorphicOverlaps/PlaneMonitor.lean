import HolomorphicOverlaps.PlaneTransmit

/-!
# Fixed analytic tests for classifying all histories

The compact set K carries the adjacency test. Its interior is used
for backward recovery. Charts and comparison disks lie in the inner
domain Ω, and the actual state maps are controlled on O.
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Field Set Metric Filter Topology

structure Monitor {ι : Type*} (Ω O K : Set ℂ) (φ : ι → ℂ → ℂ) where
  domain : Neighborhood Ω O φ
  subset : K ⊆ Ω
  slack : ℝ
  positive : 0 < slack
  buffer : ∀ x ∈ K, closedBall x slack ⊆ Ω
  gain : ℝ
  unit : 1 ≤ gain
  lip : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖φ i x - φ i y‖ ≤ gain * ‖x - y‖
  price : ℕ
  price_pos : 0 < price
  transmit : ∀ i, Propagation.Reach O (φ i '' K) K price
  expose : ℕ
  expose_pos : 0 < expose
  read : Propagation.Reach O K (closure Ω) expose

variable {ι : Type*} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}

theorem monitor [Finite ι] (h : Neighborhood Ω O φ) (hK : IsCompact K)
    (hk : K ⊆ Ω) (hn : (interior K).Nonempty) : Nonempty (Monitor Ω O K φ) := by
  obtain ⟨δ, hδ, hd⟩ := hK.exists_cthickening_subset_open h.domain hk
  have hs (x : ℂ) (hx : x ∈ K) : closedBall x δ ⊆ Ω :=
    fun y hy => hd (mem_cthickening_of_dist_le y x δ K hx (mem_closedBall.mp hy))
  have hu : ∀ᶠ B : ℝ in atTop, ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖φ i x - φ i y‖ ≤ B * ‖x - y‖ := by
    apply eventually_all.mpr
    intro i
    obtain ⟨A, _, ha⟩ := compact_upper h.compact ((h.letters i).analytic.mono h.contains)
    filter_upwards [eventually_ge_atTop A] with B hb
    intro x hx y hy
    exact (ha y (subset_closure hy) x (subset_closure hx)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  obtain ⟨B, hb, hl⟩ := ((eventually_ge_atTop 1).and hu).exists
  obtain ⟨N, hN, h₁⟩ := Propagation.letters h.outer h.connected h.letters hK (hk.trans h.sub) hn
  have hx : (O ∩ interior K).Nonempty := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, h.sub (hk (interior_subset hx)), hx⟩
  obtain ⟨M, hM, h₂⟩ := Propagation.compact_reach h.outer h.connected hx h.compact h.contains
  exact ⟨⟨h, hk, δ, hδ, hs, B, hb, hl, N, hN, h₁, M, hM, h₂⟩⟩

lemma Monitor.word_lip (g : Monitor Ω O K φ) (w : List ι) {x y : ℂ}
    (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖word φ w x - word φ w y‖ ≤ g.gain ^ w.length * ‖x - y‖ := by
  induction w generalizing x y with
  | nil => simp [word]
  | cons i w ih =>
    have hh := zero_le_one.trans g.unit
    simp only [word, Function.comp_apply, List.length_cons, pow_succ, mul_assoc]
    exact (ih (g.domain.maps i hx) (g.domain.maps i hy)).trans
      (mul_le_mul_of_nonneg_left (g.lip i x hx y hy) (by positivity))

end HolomorphicOverlaps.History
