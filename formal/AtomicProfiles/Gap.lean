import AtomicProfiles.Support

/-! The constant remainder gives a common shifted grid. In the other
case the nonzero level polynomial has much smaller degree. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Polynomial

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {m b : ℕ}

def Grid (b m : ℕ) (ω : ℂ) := {x : Torus | first x ^ (b^m-1) = ω}

lemma grid_closed (b m : ℕ) (ω : ℂ) : IsClosed (Grid b m ω) := by
  have hf : Continuous first := continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact isClosed_eq (hf.pow _) continuous_const

lemma grid_phase (hb : 2 ≤ b) (h : MeasurePreserving (times b) μ μ)
    {ω : ℂ} (he : ∀ᵐ x ∂μ, first x ^ (b^m-1) = ω) : ω^(b-1) = 1 := by
  obtain ⟨x, hx, hy⟩ := (he.and (h.quasiMeasurePreserving.ae he)).exists
  change first (times b x)^(b^m-1) = ω at hy
  rw [(first_coordinate hb h).step, ← pow_mul, Nat.mul_comm, pow_mul, hx] at hy
  have hn : ω ≠ 0 := hx ▸ pow_ne_zero _ (first_nonzero x)
  apply mul_right_cancel₀ hn
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b), hy, one_mul]

theorem exact_grid_or_gap (hb : 2 ≤ b) (hm : 0 < m)
    (h : MeasurePreserving (times b) μ μ) (hz : bestSq μ (times b) first m = 0) :
    (∃ ω : ℂ, ω^(b-1) = 1 ∧ μ.support ⊆ Grid b m ω) ∨
    AtMost μ (2 * (b^(m-1)-1)) := by
  obtain ⟨w, hw, he⟩ := zero_polynomial hb h hz
  let R := lowerTerms b w
  have hr : ∀ᵐ x ∂μ, R.eval (first x) = first x^(b^m-1) := by
    filter_upwards [he] with x hx
    exact lower_on_root w hx
  rcases Nat.eq_zero_or_pos R.natDegree with hd|hd
  · left
    have hc : ∀ᵐ x ∂μ, first x^(b^m-1) = R.coeff 0 := by
      filter_upwards [hr] with x hx
      rw [← hx, eq_C_of_natDegree_eq_zero hd, eval_C, coeff_C_zero]
    exact ⟨R.coeff 0, grid_phase hb h hc, Measure.support_subset_of_isClosed
      (grid_closed b m _) hc⟩
  · right
    have hd' := level_degree (lower_origin hb hm w hw) hd
    have hn : 0 < (level R).natDegree := by rw [hd']; exact Nat.mul_pos (by decide) hd
    apply roots_cover (ne_zero_of_natDegree_gt hn)
    · rw [hd']
      exact Nat.mul_le_mul_left 2 (lower_degree hb hm w)
    · filter_upwards [hr] with x hx
      apply level_root (norm_first x)
      rw [hx, norm_pow, norm_first, one_pow]

end AtomicProfiles
