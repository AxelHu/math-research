import ReturnEntropy.Transfer

/-! Dyadic sampling may start at any sufficiently large threshold. -/
noncomputable section
namespace ReturnEntropy

open MeasureTheory Filter Real

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {p q : ℕ}

def Invariant (p : ℕ) (μ : Measure UnitAddCircle) :=
  MeasurePreserving (fun x : UnitAddCircle => p • x) μ μ

/-- The arithmetic part, stated only for the first frequency. -/
def ConcentrationPrinciple (p q : ℕ) (σ C : ℝ) : Prop :=
  ∀ (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν],
    Invariant p ν → Invariant q ν → ∀ n : ℝ, 1 ≤ n →
    ν.real {x | exp (-n) ≤ ‖x‖} ≤ C * n ^ σ * (∫ x, ‖x‖ ^ 2 ∂ν)

theorem frequency_lift {σ C : ℝ} (hp : Invariant p μ) (hq : Invariant q μ)
    (principle : ConcentrationPrinciple p q σ C) :
    Concentration μ σ C := by
  intro l n hn
  let f : UnitAddCircle → UnitAddCircle := fun x => l • x
  have mf : Measurable f := (continuous_id.nsmul l).measurable
  have hf : MeasurePreserving f μ (μ.map f) := ⟨mf, rfl⟩
  have inv {a : ℕ} (ha : Invariant a μ) : Invariant a (μ.map f) := by
    apply hf.of_semiconj ha _ (continuous_id.nsmul a).measurable
    intro x
    change l • (a • x) = a • (l • x)
    rw [← mul_smul, ← mul_smul, Nat.mul_comm]
  haveI : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply mf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h := principle (μ.map f) (inv hp) (inv hq) n hn
  have hb : MeasurableSet {x : UnitAddCircle | exp (-n) ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  rw [measureReal_def, Measure.map_apply mf hb,
    integral_map_of_stronglyMeasurable mf (continuous_norm.pow 2).stronglyMeasurable] at h
  exact h

theorem dyadic_fourier {σ C a D : ℝ} (pos : 2 ≤ p)
    (hp : Invariant p μ) (hq : Invariant q μ)
    (principle : ConcentrationPrinciple p q σ C) (hc : 0 ≤ C)
    (hs : 0 ≤ σ) (ha : σ < a) (hd : 0 ≤ D)
    (near : ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ exp d ∧ 1 - ‖coefficient μ k‖ ≤ D * (d : ℝ)^(-a)) :
    ∀ᵐ x ∂μ, x ∈ rationalPoints := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp near
  have h (j : ℕ) := hm (m+2^j) (Nat.le_add_right _ _)
  choose k hk size cost using h
  let u : ℕ → ℝ := fun j => (m : ℝ) + 2^j + p
  have hpow (j : ℕ) : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hm' : Monotone u := fun _ _ hj =>
    add_le_add_left (add_le_add_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) _) _
  have hi (j : ℕ) : (2 : ℝ)^j ≤ u j := by
    unfold u
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p]
  have grow : Tendsto u atTop atTop := tendsto_atTop_mono hi
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  refine weighted_fourier pos hp (frequency_lift hp hq principle) hc hm'
    (fun j => (hpow j).trans (hi j)) grow hk ?_ ?_
  · intro j
    have bound : (↑(p-1) : ℝ) ≤ exp (p : ℝ) :=
      (Nat.cast_le.mpr (Nat.sub_le p 1)).trans
        (by linarith [add_one_le_exp (p : ℝ)])
    unfold u
    rw [Nat.cast_mul, Real.exp_add, mul_comm _ (exp (p : ℝ))]
    apply mul_le_mul bound _ (by positivity) (exp_pos _).le
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using size j
  · apply summable_windows (A := (m : ℝ) + p + 3) (D := D) ha hs
      (by positivity) (fun j => by unfold u; positivity) _ (fun j =>
        sub_nonneg.mpr (coefficient_le _))
    · intro j
      have hneg : -a ≤ 0 := by linarith
      refine (cost j).trans (mul_le_mul_of_nonneg_left ?_ hd)
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm (-a),
        Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hneg
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      exact le_add_of_nonneg_left (by positivity)
    · intro j
      unfold u
      rw [pow_succ]
      nlinarith [hpow j, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p,
        mul_nonneg (show (0 : ℝ) ≤ (m : ℝ) + p by positivity)
          (sub_nonneg.mpr (hpow j))]

end ReturnEntropy
