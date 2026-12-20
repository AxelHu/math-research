import SpectralSampling.ShortReturn

/-!
# Period tails for independently chosen dictionaries
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (A : ℕ → Waves μ)

def largeLoss (j : ℕ) :=
  {x | 1/18 ≤ (2:ℝ)^j * (A (2^j)).loss (2^j) x}

def dyadicError (j : ℕ) := (2:ℝ)^j * (A (2^j)).err unitPhase (2^j)

omit [IsFiniteMeasure μ] in
theorem dyadicError_nonneg (j : ℕ) : 0 ≤ dyadicError A j :=
  mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _))

theorem largeLoss_mass (j : ℕ) :
    μ (largeLoss A j) ≤ ENNReal.ofReal (18*dyadicError A j) := by
  let s := A (2^j)
  have hp : 0 ≤ᵐ[μ] (fun x => (2:ℝ)^j * s.loss (2^j) x) := by
    filter_upwards [s.loss_nonneg (2^j)] with x hx
    exact mul_nonneg (by positivity) hx
  have h := mul_meas_ge_le_integral_of_nonneg hp ((s.loss_int (2^j)).const_mul _) (1/18)
  rw [integral_const_mul, s.loss_mean] at h
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
    (mul_nonneg (by norm_num) (dyadicError_nonneg A j))).mpr
  change μ.real (largeLoss A j) ≤ _
  change (1:ℝ)/18 * μ.real (largeLoss A j) ≤ dyadicError A j at h
  linarith

theorem dictionary_cover (J : ℕ) :
    beyond J ≤ᵐ[μ] ⋃ i : ℕ, largeLoss A (i+J) := by
  let M := 2^J
  obtain ⟨r,hr,hL,he⟩ := (A M).short_return (by unfold M; positivity : 0 < M)
  have hq : ∀ᵐ x ∂μ, ∀ m, distanceEnergy μ r x ≤
      4*(A m).loss m x + (m:ℝ)*(distanceEnergy μ r x)^2 :=
    ae_all_iff.mpr (fun m => (A m).packet_obstruction r m)
  filter_upwards [he, hq, energy_nonneg μ r, energy_detects (A M).preserves r]
    with x hx hquad hd hzero
  intro hb
  by_contra hn
  have hsmall : ∀ j ≥ J, (2:ℝ)^j * (A (2^j)).loss (2^j) x < 1/18 := by
    intro j hj
    have hnot : x ∉ largeLoss A j := fun hh => hn
      (Set.mem_iUnion.mpr ⟨j-J, by rwa [Nat.sub_add_cancel hj]⟩)
    exact lt_of_not_ge hnot
  have hu : distanceEnergy μ r x ≤ 2/(3*(2:ℝ)^J) := by
    have hs := hsmall J le_rfl
    unfold M at hx
    push_cast at hx
    exact hx hs
  refine hb r hr hL (hzero (positive_gap (W := fun m => (A m).loss m x)
    hd hu ?_ hsmall))
  intro m
  rw [add_comm]
  exact hquad m

theorem exceptional_tail (hs : Summable (dyadicError A)) (J : ℕ) :
    (∑' i : ℕ, μ (largeLoss A (i+J))) ≤
      ENNReal.ofReal (18 * ∑' i : ℕ, dyadicError A (i+J)) := by
  have h := (summable_nat_add_iff J).mpr hs
  rw [← h.tsum_mul_left 18, ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (by norm_num) (dyadicError_nonneg A _)) (h.mul_left 18)]
  exact ENNReal.tsum_le_tsum (fun i => largeLoss_mass A (i+J))

theorem dictionary_mass (hs : Summable (dyadicError A)) (J : ℕ) :
    μ (beyond J) ≤ ENNReal.ofReal (18 * ∑' i : ℕ, dyadicError A (i+J)) :=
  (measure_mono_ae (dictionary_cover A J)).trans
    ((measure_iUnion_le _).trans (exceptional_tail A hs J))

/-- No nesting, shared phase order, optimality or convergence assumption. -/
theorem dictionary_atomic (hs : Summable (dyadicError A)) :
    ∀ᵐ x ∂μ, ∃ a : ℚ, x = (a:ℝ) := by
  have hbound := exceptional_tail A hs 0
  simp only [Nat.add_zero] at hbound
  have hev := ae_eventually_notMem
    (ne_of_lt (hbound.trans_lt ENNReal.ofReal_lt_top))
  have ha : ∀ᵐ x ∂μ, ∀ J, x ∈ beyond J → x ∈ ⋃ i : ℕ, largeLoss A (i+J) :=
    ae_all_iff.mpr (dictionary_cover A)
  filter_upwards [hev,ha] with x hx hc
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hx
  by_contra hn
  have hb : x ∈ beyond J := fun r hr _ hk => hn (rational_of_periodic hr hk)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc J hb)
  exact hJ (i+J) (Nat.le_add_left _ _) hi

end
end SpectralSampling
