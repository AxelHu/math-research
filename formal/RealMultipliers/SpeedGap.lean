import RealMultipliers.SpeedSteps

/-! Telescoping with the weighted edit bound. The common statistics are
imposed only at the initial window length. -/

noncomputable section
open Set Metric Filter Topology
namespace RealMultipliers
open Blocks Discount

variable {ι : Type*} [DecidableEq ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {x y z : ℂ}
    {r θ A C : ℝ} {a : ι → ℝ} {u v : List ι} {k : ℕ}

theorem LogGap.close {s b : ℝ} (hr : 0 < r) (hs : r < 1) (hb : 0 ≤ b)
    (h : ∀ m : ℕ, LogGap y z (s + b * r ^ m)) : LogGap y z s := by
  choose t ht hnorm using h
  have ha : ∀ m, t m ∈ closedBall 0 (s + b) := by
    intro m
    rw [mem_closedBall, dist_zero_right]
    exact (hnorm m).trans (add_le_add le_rfl
      (mul_le_of_le_one_right hb (pow_le_one₀ hr.le hs.le)))
  obtain ⟨l, _, σ, hσ, hl⟩ := (isCompact_closedBall (0 : ℂ) (s+b)).tendsto_subseq ha
  refine ⟨l, ?_, ?_⟩
  · have he := (Complex.continuous_exp.continuousAt.tendsto.comp hl).mul_const z
    exact tendsto_nhds_unique he (tendsto_const_nhds.congr fun n => (ht (σ n)).symm)
  · have hlim : Tendsto (fun m : ℕ => s + b*r^m) atTop (𝓝 s) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hs).const_mul b).const_add s
    exact le_of_tendsto_of_tendsto hl.norm (hlim.comp hσ.tendsto_atTop)
      (Eventually.of_forall fun n => hnorm (σ n))

namespace Speeds

variable (S : Speeds Ω φ r θ a) (P : Probe Ω φ x r A)
    (hC : 0 < C) (T : TollBound φ x r C a)
include S P hC T

theorem weighted_sum (he : u.length = v.length)
    (hc : (cyclic (k+1) u).Perm (cyclic (k+1) v)) (m : ℕ) :
    let B := 2*C / (1-r) * min ((u.length : ℝ) / (k+1 : ℕ)) (changes u v : ℝ)
    LogGap (approximant φ x (k+m+1) u) (approximant φ x (k+m+1) v)
      (B * r^k - B * r^(k+m)) := by
  intro B
  induction m with
  | zero =>
    have e : approximant φ x (k+1) u = approximant φ x (k+1) v :=
      (hc.map (evaluation φ x)).prod_eq
    simp only [Nat.add_zero, sub_self, e]
    exact LogGap.refl _
  | succ m ih =>
    have hr := S.pos
    have hd := sub_pos.mpr S.small
    have hu : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    have hv : ((k+1 : ℕ) : ℝ) ≤ ((k+m+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k+1 ≤ k+m+2)
    have hs := observables (k := k+m+1) he S.rate_nonneg S.rate_small
      (show 0 ≤ C * r^(k+m) by positivity) (T (k+m))
    rw [show k + m.succ = k + m + 1 from Nat.add_succ k m,
      P.factor (k+m+1) u, P.factor (k+m+1) v]
    apply (hs.mul ih).mono
    have ha := min_le_min (div_le_div_of_nonneg_left (Nat.cast_nonneg u.length) hu hv)
      (le_refl (changes u v : ℝ))
    apply (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) le_rfl).trans
    apply le_of_eq
    unfold B
    rw [pow_succ r (k+m)]
    field_simp
    ring

theorem weighted_gap (he : u.length = v.length)
    (hc : (cyclic (k+1) u).Perm (cyclic (k+1) v))
    (hu : u ≠ []) (hv : v ≠ []) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (fy : word φ u y = y) (fz : word φ v z = z) :
    LogGap (deriv (word φ u) y) (deriv (word φ v) z)
      (2*C / (1-r) * min ((u.length : ℝ) / (k+1 : ℕ)) (changes u v : ℝ) * r^k) := by
  have hr := S.pos
  have hA := P.constant
  have hd := sub_pos.mpr S.small
  apply LogGap.close (b := 2 * u.length * A * r^k) hr S.small (by positivity)
  intro m
  have hu' := P.terminal u hu hy fy (k+m)
  have hv' := (P.terminal v hv hz fz (k+m)).symm
  rw [← he] at hv'
  apply ((hu'.trans (S.weighted_sum P hC T he hc m)).trans hv').mono
  have hh : 0 ≤ 2*C / (1-r) * min ((u.length : ℝ) / (k+1 : ℕ)) (changes u v : ℝ)
      * r^(k+m) := by positivity
  rw [pow_add] at hh ⊢
  linarith

end Speeds
end RealMultipliers
