import RealMultipliers.Terminal
import RealMultipliers.Tail

/-! Telescoping the finite cyclic approximants. Changes in starts are the only
terms charged at a refinement, even when the depth exceeds the period. -/
noncomputable section
open Set Filter Topology Metric
namespace RealMultipliers
open Blocks

variable {ι : Type*} [DecidableEq ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {x y z : ℂ}
  {q A : ℝ} {u v : List ι}

namespace Probe
variable (P : Probe Ω φ x q A)
include P

theorem refinement_gap (he : u.length = v.length) (k : ℕ) :
    LogGap ((cyclic (k+2) u).map (refinement φ x (k+1))).prod
      ((cyclic (k+2) v).map (refinement φ x (k+1))).prod
      (affected u.length (changes u v) (k+2) * (2 * (A * q ^ k))) := by
  have h := LogGap.products (refinement φ x (k+1))
    (show (cyclic (k+2) u).length = (cyclic (k+2) v).length by
      simpa only [cyclic_length] using he)
    (fun b hb => P.step (cyclic_full u (k+2) b hb))
    (fun b hb => P.step (cyclic_full v (k+2) b hb))
  have hq := P.pos
  have hA := P.constant
  exact h.mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (cyclic_changed he (k+2))) (by positivity))

theorem telescope (he : u.length = v.length) {k : ℕ}
    (hc : (cyclic (k+1) u).Perm (cyclic (k+1) v)) (m : ℕ) :
    LogGap (approximant φ x (k+m+1) u) (approximant φ x (k+m+1) v)
      (allowance u.length (changes u v) q A k -
       allowance u.length (changes u v) q A (k+m)) := by
  induction m with
  | zero =>
    have e : approximant φ x (k+1) u = approximant φ x (k+1) v :=
      (hc.map (evaluation φ x)).prod_eq
    simp only [Nat.add_zero, sub_self, e]
    exact LogGap.refl _
  | succ m ih =>
    rw [show k + m.succ = k + m + 1 from Nat.add_succ k m, P.factor (k+m+1) u, P.factor (k+m+1) v]
    apply ((P.refinement_gap he (k+m)).mul ih).mono
    linarith [allowance_step P.pos P.lt_one P.constant u.length (changes u v) (k+m)]

theorem periodic_gap (he : u.length = v.length) {k : ℕ}
    (hc : (cyclic (k+1) u).Perm (cyclic (k+1) v))
    (hu : u ≠ []) (hv : v ≠ []) (hy : y ∈ Ω) (hz : z ∈ Ω)
    (fy : word φ u y = y) (fz : word φ v z = z) :
    LogGap (deriv (word φ u) y) (deriv (word φ v) z)
      (allowance u.length (changes u v) q A k) := by
  let B := allowance u.length (changes u v) q A k
  have ha := P.constant
  have hq := P.pos
  have hsmall := P.lt_one
  have h : ∀ m : ℕ, LogGap (deriv (word φ u) y) (deriv (word φ v) z)
      (B + 2 * u.length * A * q ^ (k+m)) := by
    intro m
    have h1 := P.terminal u hu hy fy (k+m)
    have h2 := (P.terminal v hv hz fz (k+m)).symm
    rw [← he] at h2
    apply ((h1.trans (P.telescope he hc m)).trans h2).mono
    unfold B
    linarith [allowance_nonnegative hq hsmall ha u.length (changes u v) (k+m)]
  choose t ht hnorm using h
  have hb : ∀ m, t m ∈ closedBall 0 (B + 2 * u.length * A) := by
    intro m
    rw [mem_closedBall, dist_zero_right]
    apply (hnorm m).trans
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hq.le hsmall.le))
  obtain ⟨l, _, σ, hσ, hl⟩ :=
    (isCompact_closedBall (0 : ℂ) (B + 2*u.length*A)).tendsto_subseq hb
  refine ⟨l, ?_, ?_⟩
  · have he' := (Complex.continuous_exp.continuousAt.tendsto.comp hl).mul_const
      (deriv (word φ v) z)
    exact tendsto_nhds_unique he' (tendsto_const_nhds.congr fun n => (ht (σ n)).symm)
  · have hpow : Tendsto (fun m : ℕ => q ^ (k+m)) atTop (𝓝 0) := by
      simp only [pow_add]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hsmall).const_mul (q ^ k)
    have hlim : Tendsto (fun m : ℕ => B + 2*u.length*A*q^(k+m)) atTop (𝓝 B) := by
      simpa using (hpow.const_mul (2 * (u.length : ℝ) * A)).const_add B
    exact le_of_tendsto_of_tendsto hl.norm (hlim.comp hσ.tendsto_atTop)
      (Eventually.of_forall fun n => hnorm (σ n))

end Probe
end RealMultipliers
