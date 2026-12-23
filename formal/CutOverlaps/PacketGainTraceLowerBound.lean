import CutOverlaps.PacketGainTraceFees

/-! The uniform inverse estimate, both on the complex domain
and on the real interval. The empty product is allowed. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

namespace Atlas
variable {r : Atlas G}
namespace Fees
variable {δ : ℝ} {a b p : Piece G} {m k : ℕ}
    (t : r.Fees δ)

theorem lower (a : Piece G) {z w : ℂ} (hz : z ∈ r.V) (hw : w ∈ r.V)
    (short : a.length ≤ m) :
    dist z w ≤ (2:ℝ)^(t.D*m) * dist (r.read a z) (r.read a w) := by
  have low := t.inverse.word_lower a.length (path a) ⟨z,hz⟩ ⟨w,hw⟩
  change dist z w ≤ (2:ℝ)^(t.D*a.length) *
    dist (((multiply r.system.outer a.length (path a)).map ⟨z,hz⟩):ℂ)
      (((multiply r.system.outer a.length (path a)).map ⟨w,hw⟩):ℂ) at low
  rw [History.value_outer,History.value_outer] at low
  exact low.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ short)) dist_nonneg)

theorem lower_real (a : Piece G) (x y : unitInterval) (short : a.length ≤ m) :
    dist x y ≤ (2:ℝ)^(t.D*m) * dist (a.act x) (a.act y) := by
  have sub := r.domain.sub.trans (r.embed.trans r.system.sub)
  have low := t.lower a (sub (r.line x)) (sub (r.line y)) short
  rwa [r.trace_at,r.trace_at,Complex.isometry_ofReal.dist_eq,Complex.isometry_ofReal.dist_eq] at low

theorem segment (a : Piece G) (short : a.length ≤ m) :
    ∃ u : ℝ, (u:ℂ) ∈ r.Ω ∧ ∀ y ∈ Icc u (u+period (t.D*m)),
      ∃ x : unitInterval, (a.act x : ℝ) = y := by
  let H (x : unitInterval) : ℝ := a.act x
  have conn : IsPreconnected (range H) :=
    isPreconnected_range (continuous_evaluate a.value.val)
  have low : 1 ≤ (2:ℝ)^(t.D*m) * dist (H 0) (H 1) := by
    have h : dist (0:unitInterval) 1 = 1 := by
      change dist (0:ℝ) 1 = 1
      simp
    rw [←h]
    exact t.lower_real a 0 1 short
  have gap : period (t.D*m) ≤ dist (H 0) (H 1) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(t.D*m))
    rw [period,tolerance_cost,sub_self,tolerance,neg_zero,Real.rpow_zero]
    exact low
  rw [Real.dist_eq] at gap
  rcases le_total (H 0) (H 1) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at gap
    exact ⟨H 0,r.line (a.act 0),fun _ hy =>
      conn.Icc_subset (mem_range_self 0) (mem_range_self 1)
        ⟨hy.1,hy.2.trans (by linarith only [gap])⟩⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at gap
  exact ⟨H 1,r.line (a.act 1),fun _ hy =>
    conn.Icc_subset (mem_range_self 1) (mem_range_self 0)
      ⟨hy.1,hy.2.trans (by linarith only [gap])⟩⟩

end Fees
end Atlas
end DistinctPressure.PacketGain.Guarding
