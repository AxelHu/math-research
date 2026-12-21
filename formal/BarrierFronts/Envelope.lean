import BarrierFronts.Mixing
import Mathlib.Tactic.GCongr

/-!
# A slow envelope for a vanishing error

The input can oscillate and need not be measurable. Its envelope is
decreasing and stays above it, with a multiplicative lower bound for
future values. The rate parameter is independent of the initial time.
-/

namespace BarrierFronts.Periodic

open Real Filter Topology Set

noncomputable section

structure Control where
  a : ℝ
  ε : ℝ
  γ : ℝ → ℝ
  speed : 0 < a
  start : 0 ≤ ε
  bound : ∀ t, γ t ∈ Icc 0 (1-ε)
  decay : Tendsto γ atTop (𝓝 0)

namespace Control

variable (r : Control)

def term (z u : ℝ) := r.γ u * exp (-r.a * max (z-u) 0)

def envelope (z : ℝ) := sSup (range (r.term z))

theorem term_le (z u : ℝ) : r.term z u ≤ r.γ u := by
  refine mul_le_of_le_one_right (r.bound u).1 (exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.speed.le) (le_max_right _ _)

theorem term_le_envelope (z u : ℝ) : r.term z u ≤ r.envelope z := by
  apply le_csSup _ (mem_range_self u)
  refine ⟨1-r.ε,?_⟩
  rintro _ ⟨t,rfl⟩
  exact (r.term_le z t).trans (r.bound t).2

theorem envelope_le {z B : ℝ} (h : ∀ u, r.term z u ≤ B) : r.envelope z ≤ B := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨t,rfl⟩
  exact h t

theorem envelope_bounds (z : ℝ) : r.γ z ≤ r.envelope z ∧ r.envelope z ≤ 1-r.ε := by
  constructor
  · simpa [term] using r.term_le_envelope z z
  · exact r.envelope_le (fun u ↦ (r.term_le z u).trans (r.bound u).2)

theorem envelope_nonneg (z : ℝ) : 0 ≤ r.envelope z :=
  (r.bound z).1.trans (r.envelope_bounds z).1

theorem envelope_antitone : Antitone r.envelope := by
  intro x y hxy
  apply r.envelope_le
  intro u
  refine le_trans ?_ (r.term_le_envelope x u)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (r.bound u).1
  exact mul_le_mul_of_nonpos_left (max_le_max (sub_le_sub_right hxy _) le_rfl)
    (neg_nonpos.mpr r.speed.le)

theorem envelope_lower {x y : ℝ} (hxy : x ≤ y) :
    exp (r.a*(x-y)) * r.envelope x ≤ r.envelope y := by
  rw [mul_comm, ← le_div_iff₀ (exp_pos _)]
  apply r.envelope_le
  intro u
  rw [le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (r.term_le_envelope y u)
  rw [term,term,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (r.bound u).1
  have h : max (y-u) 0 ≤ max (x-u) 0 + (y-x) := by
    apply max_le
    · linarith [le_max_left (x-u) (0:ℝ)]
    · linarith [le_max_right (x-u) (0:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left h r.speed.le]

theorem scaled_mono : Monotone (fun z ↦ exp (r.a*z) * r.envelope z) := by
  intro x y hxy
  have h := mul_le_mul_of_nonneg_left (r.envelope_lower hxy) (exp_pos (r.a*y)).le
  rw [← mul_assoc, ← exp_add, show r.a*y + r.a*(x-y) = r.a*x by ring] at h
  exact h

theorem envelope_tendsto : Tendsto r.envelope atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall (fun z ↦ hc.trans_le (r.envelope_nonneg z))
  intro c hc
  have hγ := r.decay.eventually (gt_mem_nhds (half_pos hc))
  have hmid : Tendsto (fun z : ℝ ↦ z/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
  have hexp : Tendsto (fun z : ℝ ↦ exp (-r.a*(z/2))) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hmid.const_mul_atTop r.speed))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hγ
  filter_upwards [tendsto_atTop.1 hmid N,hexp.eventually (gt_mem_nhds (half_pos hc))]
    with z hz he
  refine lt_of_le_of_lt (r.envelope_le ?_) (half_lt_self hc)
  intro u
  rcases le_total N u with hu | hu
  · exact (r.term_le z u).trans (hN u hu).le
  apply le_trans _ (le_of_lt he)
  apply le_trans (mul_le_of_le_one_left (exp_pos _).le
    ((r.bound u).2.trans (sub_le_self _ r.start)))
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr r.speed.le)
  linarith [le_max_left (z-u) (0:ℝ)]

end Control

end

end BarrierFronts.Periodic
