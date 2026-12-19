import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The periodic pressure limit, allowing a bounded defect on complete
blocks and a separate bounded error for incomplete blocks. -/

namespace PeakCoeff

open Filter Topology

theorem periodic_rate {L : ℕ} (hL : 0 < L) (f : ℕ → ℝ) {D K : ℝ}
    (hD : 0 ≤ D)
    (hbelow : ∀ n : ℕ, -K * n ≤ f n)
    (hblock : ∀ n m : ℕ, f (L*(n+m)) ≤ f (L*n) + f (L*m) + D)
    (htail : ∀ k < L, ∃ C : ℝ, ∀ n, |f (L*n+k) - f (L*n)| ≤ C) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => f n / n) atTop (𝓝 p) := by
  let u (n : ℕ) := f (L*n) + D
  have h : Subadditive u := by
    intro n m
    unfold u
    linarith only [hblock n m]
  have hb : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨min 0 (-K*L), ?_⟩
    rintro _ ⟨n,rfl⟩
    rcases n.eq_zero_or_pos with rfl|hn
    · simpa only [Nat.cast_zero, div_zero] using min_le_left 0 (-K*L)
    · refine (min_le_right _ _).trans ((le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)).mpr ?_)
      unfold u
      have hl := hbelow (L*n)
      rw [Nat.cast_mul] at hl
      linarith only [hD, hl]
  have hu := h.tendsto_lim hb
  have hl : (L:ℝ) ≠ 0 := by positivity
  have aux (k : ℕ) (c : ℝ) :
      Tendsto (fun n : ℕ => (f (L*n)+c)/((L*n+k:ℕ):ℝ)) atTop (𝓝 (h.lim/L)) := by
    have hc : Tendsto (fun n : ℕ => (c-D)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hk : Tendsto (fun n : ℕ => (k:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hh := (hu.add hc).div (hk.const_add (L:ℝ)) (by simpa only [add_zero] using hl)
    rw [add_zero, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (u n / n + (c-D)/n)/(L+k/(n:ℝ)) = _
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp only [u,Nat.cast_add,Nat.cast_mul,← add_div]
    rw [show f (L*n)+D+(c-D)=f (L*n)+c by ring, add_div' _ _ _ hn',
      div_div_div_cancel_right₀ hn']
  refine ⟨h.lim/L, ?_⟩
  intro s hs
  refine Eventually.atTop_of_arithmetic hL.ne' ?_
  intro k hk
  obtain ⟨C,hC⟩ := htail k hk
  have HT : Tendsto (fun n : ℕ => f (L*n+k)/((L*n+k:ℕ):ℝ)) atTop
      (𝓝 (h.lim/L)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux k (-C)) (aux k C)
    · filter_upwards with n
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [(abs_le.mp (hC n)).1]
    · filter_upwards with n
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [(abs_le.mp (hC n)).2]
  exact HT hs

end PeakCoeff
