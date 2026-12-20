import SpectralSampling.Conditional

/-!
# A bound for the mass outside short periods and the atomicity threshold

A row may have a different list of weights from every other row.
No ergodicity or common finite period is required.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

def beyond (J : ℕ) := {x : ℝ | ∀ r, 0 < r → r ≤ periodBudget (2^J) → ¬periodic x r}

namespace Profile

variable {μ : Measure ℝ} (s : Profile μ)

def exceptional (j : ℕ) := {x | 1/18 ≤ (2:ℝ)^j*tail (s.weight x) (2^j)}

def dyadicMass (j : ℕ) := (2:ℝ)^j*s.error (2^j)

theorem dyadicMass_nonneg (j : ℕ) : 0 ≤ s.dyadicMass j :=
  mul_nonneg (by positivity) (s.error_nonneg _)

theorem dyadicMass_summable (hs : Summable s.error) : Summable s.dyadicMass :=
  (summable_condensed_iff_of_nonneg s.error_nonneg
    (fun _ _ _ h => s.error_antitone h)).mpr hs

theorem outside_short_periods (J : ℕ) :
    beyond J ≤ᵐ[μ] ⋃ i : ℕ, s.exceptional (i+J) := by
  filter_upwards [s.nonneg, s.total, s.projection, s.zero_periodic] with x hx ht hb hz
  intro hbad
  by_contra hn
  have hsmall : ∀ j ≥ J, (2:ℝ)^j*tail (s.weight x) (2^j) < 1/18 := by
    intro j hj
    have he : x ∉ s.exceptional j := by
      intro he
      apply hn
      exact Set.mem_iUnion.mpr ⟨j-J, by rwa [Nat.sub_add_cancel hj]⟩
    exact lt_of_not_ge he
  obtain ⟨r,hr,hL,hzero⟩ := period_from_tails hx ht hb hsmall
  exact hbad r hr hL (hz r hzero)

section
variable [IsFiniteMeasure μ]

theorem exceptional_bound (j : ℕ) :
    μ (s.exceptional j) ≤ ENNReal.ofReal (18*s.dyadicMass j) := by
  have hnn : 0 ≤ᶠ[ae μ] (fun x => (2:ℝ)^j*tail (s.weight x) (2^j)) := by
    filter_upwards [s.tail_nonneg] with x hx
    exact mul_nonneg (by positivity) (hx _)
  have h := mul_meas_ge_le_integral_of_nonneg hnn
    ((s.integrable_tail (2^j)).const_mul ((2:ℝ)^j)) (1/18)
  rw [integral_const_mul] at h
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
    (mul_nonneg (by norm_num) (s.dyadicMass_nonneg j))).mpr
  change μ.real (s.exceptional j) ≤ _
  change (1:ℝ)/18 * μ.real (s.exceptional j) ≤ s.dyadicMass j at h
  linarith

theorem exceptional_summable (hs : Summable s.dyadicMass) (J : ℕ) :
    (∑' i : ℕ, μ (s.exceptional (i+J))) ≤
      ENNReal.ofReal (18 * ∑' i : ℕ, s.dyadicMass (i+J)) := by
  have h := (summable_nat_add_iff J).mpr hs
  rw [← h.tsum_mul_left 18, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (by norm_num) (s.dyadicMass_nonneg _)) (h.mul_left 18)]
  exact ENNReal.tsum_le_tsum (fun i => s.exceptional_bound (i+J))

/-- Quantitative period bound with the dyadic series starting at J. -/
theorem period_mass (hs : Summable s.dyadicMass) (J : ℕ) :
    μ (beyond J) ≤ ENNReal.ofReal (18 * ∑' i : ℕ, s.dyadicMass (i+J)) :=
  (measure_mono_ae (s.outside_short_periods J)).trans
    ((measure_iUnion_le _).trans (s.exceptional_summable hs J))

/-- The square-summable approximation criterion, given conditional spectral data. -/
theorem rational_support (hs : Summable s.error) :
    ∀ᵐ x ∂μ, ∃ a : ℚ, x = (a:ℝ) := by
  have hbound := s.exceptional_summable (s.dyadicMass_summable hs) 0
  simp only [Nat.add_zero] at hbound
  have hev := ae_eventually_notMem
    (ne_of_lt (hbound.trans_lt ENNReal.ofReal_lt_top))
  filter_upwards [hev, s.nonneg, s.total, s.projection, s.zero_periodic] with x he hx ht hb hz
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  have hsmall : ∀ j ≥ J, (2:ℝ)^j*tail (s.weight x) (2^j) < 1/18 :=
    fun j hj => lt_of_not_ge (hJ j hj)
  obtain ⟨r,hr,_,hzero⟩ := period_from_tails hx ht hb hsmall
  exact rational_of_periodic hr (hz r hzero)

end

/-- A fixed threshold applies to all rows in the constant-tail case. -/
theorem fixed_period_budget {J : ℕ}
    (hs : ∀ j ≥ J, s.dyadicMass j < 1/18)
    (hfixed : ∀ᵐ x ∂μ, ∀ m, tail (s.weight x) m = s.error m) :
    ∀ᵐ x ∂μ, ∃ r, 0 < r ∧ r ≤ periodBudget (2^J) ∧ periodic x r := by
  filter_upwards [hfixed, s.nonneg, s.total, s.projection, s.zero_periodic] with x he hx ht hb hz
  have hsmall : ∀ j ≥ J, (2:ℝ)^j*tail (s.weight x) (2^j) < 1/18 := by
    intro j hj
    rw [he]
    exact hs j hj
  obtain ⟨r,hr,hL,hzero⟩ := period_from_tails hx ht hb hsmall
  exact ⟨r,hr,hL,hz r hzero⟩

end Profile
end
end SpectralSampling
