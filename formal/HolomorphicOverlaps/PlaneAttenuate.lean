import HolomorphicOverlaps.PlaneDamping

/-!
# Decay on an entire arrival disk after taking one common continuation
-/

noncomputable section
namespace HolomorphicOverlaps

variable {x p : ℂ} {c s d e τ η A r U : ℝ} {n k : ℕ} {f : ℂ → ℂ}

theorem Buffered.attenuate (hf : Buffered f p r e η) (he : 0 < e)
    (hd : 0 ≤ d) (hs : 0 < s) (hτ : 0 ≤ τ) (hη : η ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hn : (1/4 : ℝ)^n ≤ c/2)
    (ht : τ ≤ cutoff c n ^ k) (hx : x ∈ Metric.closedBall p r)
    (hz : Cloud (fun z => z ∈ Metric.closedBall p r ∧ ‖f z‖ ≤ 2*τ ∧
      ‖z - x‖ ≤ (1/4)^k*d) n (c^k*s))
    (hb : c^k * U ≤ 2*τ + ‖f x‖) :
    U ≤ amplitude (sampleGain d s) d e n * (1/2)^k := by
  have hA := sampleGain_one hd hs
  have hck := pow_le_one₀ hc.le hc' (n := k)
  have hA' : 1 ≤ sampleGain d s / c^k :=
    (le_div_iff₀ (pow_pos hc k)).mpr (by rw [one_mul]; exact hck.trans hA)
  have hi := hf.interpolate he (by positivity : 0 ≤ 2*τ) (by positivity)
    hA' (sampleGain_upper hd hs hc k) hx hz
  have hd₁ := decay_data hc (zero_le_one.trans hA) ht
  have hd₂ := decay_remainder hd he hη hn k
  have he' : τ ≤ c^k * (1/2)^k :=
    (cutoff_bound ht).trans (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) hck))
  apply le_of_mul_le_mul_left _ (pow_pos hc k)
  unfold amplitude
  linarith

end HolomorphicOverlaps
