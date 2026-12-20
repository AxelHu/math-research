import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Incidence budgets in the weighted construction

Use θ = 2^(-1/16). In layer h the inverse radius is θ^h, the
normalized incidence is K times the count divided by M, and the
light cutoff is c θ^(12h). The charge bounds sum over all layers.
-/

namespace VerticalPrediction

noncomputable section

lemma sum_layers {θ D : ℝ} (ht : 0 < θ) (ht' : θ < 1) (hd : 0 ≤ D)
    {r : ℕ} (hr : 0 < r) (H : Finset ℕ) (u : ℕ → ℝ)
    (hu : ∀ h ∈ H, u h ≤ D * (θ^h)^r) :
    (∑ h ∈ H, u h) ≤ D * (1 - θ^r)⁻¹ := by
  have ha : 0 ≤ θ^r := by positivity
  have hb := pow_lt_one₀ ht.le ht' hr.ne'
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one ha hb]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have he (h : ℕ) : (θ^h)^r = (θ^r)^h := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [he]
  exact (summable_geometric_of_lt_one ha hb).sum_le_tsum _ (fun _ _ => by positivity)

theorem light_budget {θ c : ℝ} (ht : 0 < θ) (ht' : θ < 1) (hc : 0 ≤ c)
    (hc' : c ≤ 1-θ^4) (H : Finset ℕ) (s : ℕ → ℝ) :
    (∑ h ∈ H, if s h ≤ c * (θ^h)^12 then s h / (θ^h)^8 else 0) ≤ 1 := by
  have hd : 0 < 1-θ^4 := sub_pos.mpr (pow_lt_one₀ ht.le ht' (by decide))
  refine (sum_layers ht ht' hc (show 0 < 4 by decide) H _ ?_).trans ?_
  · intro h _
    split
    · rename_i hl
      rw [div_le_iff₀ (by positivity)]
      exact hl.trans_eq (by ring)
    · positivity
  · rw [← div_eq_mul_inv, div_le_iff₀ hd, one_mul]
    exact hc'

theorem heavy_budget {θ c C G : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hG : 0 ≤ G)
    {B : Type*} [Fintype B] (H : Finset ℕ) (s : ℕ → B → ℝ) (d : ℕ → ℝ)
    (hn : ∀ h ∈ H, ∀ b, 0 ≤ s h b)
    (hs : ∀ h ∈ H, ∑ b, s h b ≤ G * (θ^h)^15)
    (hd : ∀ h ∈ H, d h ≤ C / θ^h) :
    (∑ h ∈ H, ∑ b, if c * (θ^h)^12 < s h b then d h else 0)
      ≤ C * G / c * (1 - θ^2)⁻¹ := by
  refine sum_layers ht ht' (by positivity : 0 ≤ C*G/c) (show 0 < 2 by decide) H _ ?_
  intro h hh
  have hw : 0 ≤ C / (c*(θ^h)^13) := by positivity
  calc
    _ ≤ ∑ b, C / (c*(θ^h)^13) * s h b := by
      refine Finset.sum_le_sum fun b _ => ?_
      split
      · rename_i he
        refine (hd h hh).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he.le hw)
        field_simp
      · exact mul_nonneg hw (hn h hh b)
    _ = C / (c*(θ^h)^13) * ∑ b, s h b := (Finset.mul_sum ..).symm
    _ ≤ C / (c*(θ^h)^13) * (G * (θ^h)^15) :=
      mul_le_mul_of_nonneg_left (hs h hh) hw
    _ = _ := by field_simp

end
end VerticalPrediction
