import RealMultipliers.SpeedGap
import RealMultipliers.SpeedPeak

/-! Sharp length and edit constraints in coordinates with a local derivative
cap. The cap need not be attained for the estimates themselves. -/

noncomputable section
namespace RealMultipliers.Family
open Blocks

variable {ι : Type*} [Finite ι] [DecidableEq ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {r : ℝ}
    (F : Family Ω φ) (hr : 0 < r) (hs : r < 1) (hcap : LocalCap Ω φ r)
include F hr hs hcap

theorem weighted_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 0 < k → ∀ (u v : List ι), u ≠ [] → v ≠ [] →
      u.length = v.length →
      (∀ b : List ι, (cyclic k u).count b = (cyclic k v).count b) →
      ∀ y ∈ Ω, ∀ z ∈ Ω, word φ u y = y → word φ v z = z →
        ∃ t : ℂ, Complex.exp t = deriv (word φ u) y / deriv (word φ v) z ∧
          ‖t‖ ≤ C * min ((u.length : ℝ) / k) (changes u v : ℝ) * r^k := by
  obtain ⟨θ, a, S⟩ := F.speeds hr hs hcap
  obtain ⟨x, A, P⟩ := F.probe hr hs S.diameter
  obtain ⟨C, hC, T⟩ := S.steps P
  have hd := sub_pos.mpr hs
  refine ⟨2*C/(1-r)/r, by positivity, ?_⟩
  rintro (_ | k) hk u v hu hv he hc y hy z hz fy fz
  · omega
  have hg := S.weighted_gap P hC T he (List.perm_iff_count.mpr hc) hu hv hy hz fy fz
  obtain ⟨t, ht, hnorm⟩ := hg.cancel (F.word_regular v hz)
  refine ⟨t, by rwa [mul_one] at ht, hnorm.trans_eq ?_⟩
  rw [pow_succ]
  field_simp

theorem weighted_forcing :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 0 < k → ∀ (u v : List ι), u ≠ [] → v ≠ [] →
      u.length = v.length →
      (∀ b : List ι, (cyclic k u).count b = (cyclic k v).count b) →
      ∀ y ∈ Ω, ∀ z ∈ Ω, word φ u y = y → word φ v z = z →
        ‖deriv (word φ u) y / deriv (word φ v) z - 1‖ ≤
          Real.exp (C * min ((u.length : ℝ) / k) (changes u v : ℝ) * r^k) - 1 := by
  obtain ⟨L, hL, hb⟩ := F.weighted_log hr hs hcap
  refine ⟨3*L, by positivity, ?_⟩
  intro k hk u v hu hv hn hc y hy z hz fy fz
  obtain ⟨t, ht, he⟩ := hb k hk u v hu hv hn hc y hy z hz fy fz
  rw [← ht]
  apply (exp_error t).trans
  apply sub_le_sub_right _ 1
  apply Real.exp_le_exp.mpr
  rw [mul_assoc 3, mul_assoc 3]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem weighted_necessary {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → ∀ s : ℕ, ∀ u v : List ι, u ≠ [] → v ≠ [] →
      Swaps s u v → (∀ b : List ι, (cyclic k u).count b = (cyclic k v).count b) →
      ∀ y ∈ Ω, ∀ z ∈ Ω, word φ u y = y → word φ v z = z →
        δ ≤ ‖deriv (word φ u) y / deriv (word φ v) z - 1‖ →
          c * k / r^k ≤ u.length ∧ c / r^k ≤ s := by
  obtain ⟨C, hC, hforce⟩ := F.weighted_forcing hr hs hcap
  have hlog := Real.log_pos (show (1 : ℝ) < 1 + δ by linarith)
  let c := Real.log (1+δ) / C
  have hpos : 0 < c := by unfold c; positivity
  refine ⟨c/2, by positivity, ?_⟩
  intro k hk s u v hu hv hsw hc y hy z hz fy fz hd
  have hf := hd.trans (hforce k hk u v hu hv hsw.perm.length_eq hc y hy z hz fy fz)
  have hl : c / r^k ≤ min ((u.length : ℝ) / k) (changes u v : ℝ) := by
    unfold c
    rw [div_le_iff₀ (by positivity), div_le_iff₀ hC, Real.log_le_iff_le_exp (by positivity)]
    rw [mul_comm _ C, ← mul_assoc]
    linarith
  have ha := hl.trans (min_le_left _ _)
  have hb := hl.trans (min_le_right _ _)
  have ht : (changes u v : ℝ) ≤ 2 * s := by exact_mod_cast hsw.hamming
  constructor
  · apply le_trans _ ((le_div_iff₀ (by positivity)).mp ha)
    calc
      _ = (c / r^k * k) / 2 := by ring
      _ ≤ _ := by linarith [show 0 < c / r^k * k by positivity]
  · rw [div_right_comm]
    linarith

end RealMultipliers.Family
