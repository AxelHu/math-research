import SpectralSampling.Best
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Ergodic threshold tests

We prove both limsup criteria in their elementary versions (the
moment-ratio parameter is one). The conclusions give a single positive
period valid almost everywhere.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem ergodic_packet (h : Ergodic twice μ) {m : ℕ} (hm : 0 < m)
    {c : ℝ} (hc : (m:ℝ)*bestSquared μ m < c) :
    ∃ s : Waves μ, ∀ᵐ x ∂μ, (m:ℝ)*s.loss m x < c := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt (f := fun b : RawList μ => b.error m)
    ((lt_div_iff₀' hp).mpr hc)
  obtain ⟨s,hs⟩ := a.packet h.toMeasurePreserving m
  refine ⟨s,?_⟩
  let B := {x | (m:ℝ)*s.loss m x < c}
  have hb : Stable μ B := measurableSet_lt ((s.loss_meas m).const_mul _) measurable_const
  rcases h.quasiErgodic.ae_mem_or_ae_notMem₀ hb.meas.nullMeasurableSet hb.same with hyes | hno
  · exact hyes
  have hi := integral_mono_ae (integrable_const c) ((s.loss_int m).const_mul (m:ℝ))
    (hno.mono (fun _ hx => le_of_not_gt hx))
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, s.loss_mean, hs] at hi
  exact False.elim (not_lt_of_ge hi ((lt_div_iff₀' hp).mp ha))

theorem strict_obstruction (h : Ergodic twice μ) {m : ℕ} (hm : 0 < m)
    {c : ℝ} (hc : (m:ℝ)*bestSquared μ m < c) (r : ℕ) :
    ∀ᵐ x ∂μ, (m:ℝ)*distanceEnergy μ r x - ((m:ℝ)*distanceEnergy μ r x)^2 < 4*c := by
  obtain ⟨s,hs⟩ := ergodic_packet h hm hc
  filter_upwards [s.packet_obstruction r m,hs] with x hx hu
  linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) m)]

theorem dyadic_ergodic (h : Ergodic twice μ) {J : ℕ}
    (ht : ∀ j ≥ J, dyadicBest μ j < 1/18) :
    ∃ r, 0 < r ∧ r ≤ periodBudget (2^J) ∧ ∀ᵐ x ∂μ, periodic x r := by
  have hs (j : ℕ) (hj : J ≤ j) : ((2^j:ℕ):ℝ) * bestSquared μ (2^j) < 1/18 := by
    push_cast
    exact ht j hj
  obtain ⟨s,hgood⟩ := ergodic_packet h (by positivity) (hs J le_rfl)
  obtain ⟨r,hr,hL,hsmall⟩ := s.short_return (by positivity : 0 < 2^J)
  refine ⟨r,hr,hL,?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ j ≥ J,
      (2:ℝ)^j*distanceEnergy μ r x - ((2:ℝ)^j*distanceEnergy μ r x)^2 < 4*(1/18) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : J ≤ j
    · have hu := strict_obstruction h (by positivity) (hs j hj) r
      push_cast at hu
      exact hu.mono (fun _ hh _ => hh)
    · exact Eventually.of_forall (fun _ hy => False.elim (hj hy))
  filter_upwards [hgood,hsmall,hall,energy_nonneg μ r,energy_detects h.toMeasurePreserving r]
    with x hx hu ha hn hz
  apply hz
  by_contra hh
  have hh' := hu hx
  push_cast at hh'
  obtain ⟨j,hj,hp,hq⟩ := dyadic_scale (lt_of_le_of_ne hn (Ne.symm hh)) hh'
  linarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq.le), ha j hj]

omit [IsProbabilityMeasure μ] in
theorem integer_gap {M : ℕ} {ε d : ℝ} (hd : 0 ≤ d) (he : 0 < ε) (hu : d ≤ 1)
    (hv : d ≤ ε) (hm : (M:ℝ)*d ≤ 1/2)
    (hq : ∀ n ≥ M, (n:ℝ)*d - ((n:ℝ)*d)^2 < 4*(1/16-ε)) : d = 0 := by
  by_contra hne
  have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  let t := (1/2:ℝ)/d
  let n := ⌊t⌋₊
  have hn : M ≤ n := Nat.le_floor ((le_div_iff₀ hpos).mpr hm)
  have ha := hq n hn
  have hb : (n:ℝ)*d ≤ 1/2 := (le_div_iff₀ hpos).mp (Nat.floor_le (by unfold t; positivity))
  have hc : 1/2 < ((n:ℝ)+1)*d := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one t)
  have hi := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ d-(1/2-(n:ℝ)*d) by linarith)
  have hj := mul_nonneg hd (show 0 ≤ d-(1/2-(n:ℝ)*d) by linarith)
  linarith [mul_nonneg hd (sub_nonneg.mpr hu)]

theorem integer_ergodic (h : Ergodic twice μ) {M : ℕ} (hM : 0 < M)
    {ε : ℝ} (he : 0 < ε) (ht : ∀ m ≥ M, (m:ℝ)*bestSquared μ m < 1/16-ε) :
    ∃ r, 0 < r ∧ ∀ᵐ x ∂μ, periodic x r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε + 2*(M:ℝ))
  have hm : M ≤ n := by
    have ha : (M:ℝ) < n := by linarith [one_div_pos.mpr he, Nat.cast_nonneg (α := ℝ) M]
    exact (Nat.cast_lt.mp ha).le
  have hp := hM.trans_le hm
  obtain ⟨s,hs⟩ := ergodic_packet h hp (ht n hm)
  obtain ⟨r,hr,_,hclose⟩ := phase_return hp s.phase
  refine ⟨r,hr,?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ m ≥ M,
      (m:ℝ)*distanceEnergy μ r x - ((m:ℝ)*distanceEnergy μ r x)^2 < 4*(1/16-ε) := by
    rw [ae_all_iff]
    intro m
    by_cases hj : M ≤ m
    · exact (strict_obstruction h (hM.trans_le hj) (ht m hj) r).mono (fun _ hh _ => hh)
    · exact Eventually.of_forall (fun _ hy => False.elim (hj hy))
  filter_upwards [hs, s.packet_return hclose, s.loss_nonneg n, hall,
    energy_nonneg μ r, energy_detects h.toMeasurePreserving r] with x hw hu hl ha hd hz
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have h2 : (0:ℝ) < n := by positivity
  have h3 : distanceEnergy μ r x ≤ 1/(n:ℝ) := by
    apply hu.trans
    have h4 := le_mul_of_one_le_left hl h1
    field_simp
    linarith
  have hv : 1/(n:ℝ) ≤ ε := by
    rw [div_le_iff₀ h2, mul_comm, ← div_le_iff₀ he]
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hb := (le_div_iff₀ h2).mp h3
  have h4 : 2*(M:ℝ) ≤ n := by linarith [one_div_pos.mpr he]
  apply hz
  exact integer_gap hd he (h3.trans (one_div_le_one_div_of_le (by norm_num) h1 |>.trans
      (by norm_num))) (h3.trans hv)
    (show (M:ℝ)*distanceEnergy μ r x ≤ 1/2 by
      linarith [mul_le_mul_of_nonneg_right h4 hd]) ha

end
end SpectralSampling
