import HolomorphicOverlaps.PlanePay

/-!
# One loss of bits in the original coordinate, fixed before the histories
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open Set Metric

variable {ι κ : Type*} {U : Type} {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)} {p : ℂ}
  {δ e a α r : ℝ} {m : ℕ} {c : Coding ι U m} {u : Bool → κ}

def Rate (v : Calibration Ω Δ L φ H c A b W δ e a α)
    (u : Bool → κ) (K : Set ℂ) (M : ℕ) : Prop :=
  Ports b u ∧ 0 < e ∧ v.η ≤ 1 ∧ K ⊆ Ω ∧
    ∃ p r, A.Room p r e ∧ ∃ pw : Power A (H '' Ω) (H '' K) e r a,
      ∀ k : ℕ, 0 < k → ∃ j : ℕ, 0 < j ∧
        v.M * (v.upper * (1/2)^ (M*k)) ≤ (1/2 : ℝ)^(pw.loss*j) ∧
        (1/2 : ℝ)^j ≤ v.lower * (1/2)^k

theorem Calibration.rate [Finite κ] (v : Calibration Ω Δ L φ H c A b W δ e a α)
    (ports : Ports b u) (ha : A.Room p r e) (he : 0 < e) (hη : v.η ≤ 1)
    (hp : closedBall p r ⊆ H '' Ω) (ho : IsPreconnected Ω)
    (hk : IsCompact K) (hs : K ⊆ Ω) : ∃ M : ℕ, 0 < M ∧ Rate v u K M := by
  have hc := v.chart.image_continuous v.domain.sub
  have h₁ := v.chart.image_open v.domain.sub v.domain.domain
  have h₂ := ho.image H hc
  have h₃ := hk.image_of_continuousOn (hc.mono hs)
  obtain ⟨pw⟩ := ha.power he v.action.lower_pos hp h₁ h₂ h₃ (image_mono hs)
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one v.chart_bounds.lower_pos
    (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨M, hM, hb⟩ := absorb_power (v.M * v.upper) (by norm_num : (0:ℝ) < 1/2)
    (pw.loss * (d+1))
  refine ⟨M, hM, ports, he, hη, hs, p, r, ha, pw, ?_⟩
  intro k hk'
  obtain ⟨j, hj, hj'⟩ := hb k hk'
  refine ⟨(d+1)*k, by positivity, ?_, ?_⟩
  · rw [← mul_assoc, ← Nat.mul_assoc]
    exact (mul_le_mul_of_nonneg_left hj
      (mul_pos v.bounds.control.constant v.chart_bounds.upper_pos).le).trans hj'
  · rw [Nat.add_mul, one_mul, pow_add]
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (Nat.le_mul_of_pos_right d hk')
    exact mul_le_mul_of_nonneg_right (h.trans hd.le) (by positivity)

end HolomorphicOverlaps.Packet
