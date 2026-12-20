import HolomorphicOverlaps.PlaneDifference

/-!
# Finite interpolation with a global remainder and a local data term

A is any number dominating one and twice the target distance divided
by the minimum separation. No derivative data at the nodes are assumed.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Metric Finset
open scoped Classical

variable {f : ℂ → ℂ} {x p : ℂ} {r e B b d s A : ℝ} {n : ℕ}

private lemma node_step (hb : 0 ≤ b) (ha : 1 ≤ A)
    (h : (2/s)*d ≤ A) (n : ℕ) :
    b + ((n : ℝ) * A^n * ((2/s)*b) + ((2/e)*d)^n * ((2/e)*B)) * d ≤
      ((n+1 : ℕ) : ℝ) * A^(n+1) * b + ((2/e)*d)^(n+1) * B := by
  have hp := zero_lt_one.trans_le ha
  have h₁ := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n+1) ha) hb
  have h₂ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n : ℝ) * A^n * b)
  push_cast
  rw [pow_succ A] at h₁
  rw [pow_succ A, pow_succ ((2 / e) * d)]
  linarith

theorem Buffered.interpolate (hf : Buffered f p r e B) (he : 0 < e)
    (hb : 0 ≤ b) (hs : 0 < s) (ha : 1 ≤ A) (hA : (2/s)*d ≤ A)
    (hx : x ∈ closedBall p r)
    (hz : Cloud (fun z => z ∈ closedBall p r ∧ ‖f z‖ ≤ b ∧ ‖z - x‖ ≤ d) n s) :
    ‖f x‖ ≤ (n : ℝ) * A^n * b + ((2/e)*d)^n * B := by
  induction n generalizing f B b with
  | zero =>
    simpa using hf.bound x (closedBall_subset_closedBall
      (le_add_of_nonneg_right he.le) hx)
  | succ n ih =>
    obtain ⟨Z, hc, hm, hl⟩ := hz
    obtain ⟨z, hZ⟩ := card_pos.mp (by omega : 0 < Z.card)
    obtain ⟨hu, hv, hw⟩ := hm z hZ
    have hz' : Cloud (fun y => y ∈ closedBall p r ∧
        ‖dslope f z y‖ ≤ (2/s)*b ∧ ‖y - x‖ ≤ d) n s := by
      refine ⟨Z.erase z, by rw [card_erase_of_mem hZ, hc]; simp, ?_, ?_⟩
      · intro y hy
        obtain ⟨hn, hy'⟩ := mem_erase.mp hy
        obtain ⟨hy₁, hy₂, hy₃⟩ := hm y hy'
        exact ⟨hy₁, slope_estimate hs hv hy₂ (hl y hy' z hZ hn), hy₃⟩
      · exact fun y hy w hw => hl y (mem_erase.mp hy).2 w (mem_erase.mp hw).2
    have hi := ih (hf.slope he hu) (by positivity) hz'
    have hh : ‖f x‖ ≤ ‖f z‖ + ‖dslope f z x‖ * ‖x - z‖ := by
      rw [← norm_dslope_pair]
      simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub (f x) (f z) 0
    rw [norm_sub_rev z x] at hw
    exact hh.trans ((add_le_add hv (mul_le_mul hi hw (norm_nonneg _)
      ((norm_nonneg _).trans hi))).trans (node_step hb ha hA n))

end HolomorphicOverlaps
