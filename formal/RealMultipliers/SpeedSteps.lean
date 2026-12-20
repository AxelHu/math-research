import RealMultipliers.SpeedDiameter

/-! A slow initial letter makes its refinement exactly one. For a fast
letter the cost is the product of all subsequent discounts. -/

noncomputable section
open Set
namespace RealMultipliers
open Blocks Discount

variable {ι : Type*} [Finite ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {x : ℂ}
    {r θ A : ℝ} {a : ι → ℝ}

def TollBound (φ : ι → ℂ → ℂ) (x : ℂ) (r C : ℝ) (a : ι → ℝ) : Prop :=
  ∀ k : ℕ, ∀ b : List ι, b.length = k+2 →
    LogGap (refinement φ x (k+1) b) 1 (C * r^k * toll a b)

theorem Speeds.steps (S : Speeds Ω φ r θ a) (P : Probe Ω φ x r A) :
    ∃ C : ℝ, 0 < C ∧ TollBound φ x r C a := by
  have F := S.family
  obtain ⟨D, hD, hdiam⟩ := S.weighted_diameter
  obtain ⟨L, hL, hlog⟩ := F.log_lipschitz F.core_compact F.core_subset
  have hθ := S.lower
  have hd := sub_pos.mpr S.strict
  have hr := S.pos
  refine ⟨L * D / ((1-θ)*θ), by positivity, ?_⟩
  intro k b hb
  cases b with
  | nil => simp at hb
  | cons i w =>
    unfold refinement
    apply LogGap.cancel _ (P.nonzero _)
    rw [List.take_succ_cons, evaluation, evaluation, toll]
    have hw : w.length = k+1 := Nat.succ.inj hb
    have hx := F.core_stable w P.anchor
    have hy := F.core_stable (w.take k) P.anchor
    rcases S.rates i with hi | ⟨hi, hconst⟩
    · have htake : (w.take k).length = k := by
        rw [List.length_take, hw, Nat.min_eq_left (Nat.le_succ _)]
      have hdrop : (w.drop k).length = 1 := by rw [List.length_drop, hw]; omega
      have hwt : value a (w.take k) * θ ≤ value a w := by
        have ht := S.value_lower (w.drop k)
        rw [hdrop, pow_one] at ht
        apply (mul_le_mul_of_nonneg_left ht (S.value_pos (w.take k)).le).trans
        simp only [value, ← List.prod_append, ← List.map_append, List.take_append_drop]
        exact le_rfl
      have hh := hdiam (w.take k) _ (F.maps (w.drop k) (F.core_subset P.anchor))
        x (F.core_subset P.anchor)
      have he : word φ (w.take k) (word φ (w.drop k) x) = word φ w x := by
        change (word φ (w.take k) ∘ word φ (w.drop k)) x = _
        rw [← word_append, List.take_append_drop]
      rw [he, htake] at hh
      apply (hlog _ hx _ hy [i]).mono
      apply (mul_le_mul_of_nonneg_left hh hL.le).trans
      rw [hi]
      calc
        _ = L * D / ((1-θ)*θ) * r^k * ((1-θ) * (value a (w.take k) * θ)) := by
          field_simp
        _ ≤ _ := by gcongr
    · rw [hconst _ hx _ hy, hi, sub_self, zero_mul, mul_zero]
      exact LogGap.refl _

end RealMultipliers
