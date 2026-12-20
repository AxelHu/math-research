import ReturnEntropy.Geometric

/-! A specific division grid at every large height, with an explicit
geometric tail constant. The arithmetic input is ConcentrationPrinciple. -/
noncomputable section
namespace ReturnEntropy

open MeasureTheory Filter Real

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {p q : ℕ}

def outsideGrids (d : ℝ) : Set UnitAddCircle :=
  {x | ∀ l : ℕ, 0 < l → (l : ℝ) ≤ exp d → l • x ≠ 0}

def tailConstant (σ a C D : ℝ) :=
  (C / 2 * D * ((1/2 : ℝ)^(-a)) * (9 : ℝ)^σ) * (1 - (2 : ℝ)^(σ-a))⁻¹

theorem decay_on_sequence {a D σ C : ℝ}
    (pos : 2 ≤ p) (hp : Invariant p μ)
    (conc : Concentration μ σ C) (hc : 0 ≤ C)
    (hs : 0 ≤ σ) (ha : σ < a) (hd : 0 ≤ D) {d : ℕ} (enough : 2*p ≤ d)
    (k : ℕ → ℕ)
    (cost : ∀ j, 1 - ‖coefficient μ (k j)‖ ≤ D * (↑((d-p) * 2^j) : ℝ)^(-a))
    (j : ℕ) (n : ℝ) (hn : 1 ≤ n) :
    μ.real {x | exp (-n) ≤ ‖((p-1)*k j) • x‖} ≤
      (C / 2 * D * ((1/2 : ℝ)^(-a)) * (d : ℝ)^(-a)) * n^σ * ((2 : ℝ)^(-a))^j := by
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hneg : -a ≤ 0 := by linarith
  have hstep : (1/2 : ℝ) * d ≤ (↑(d-p) : ℝ) := by
    rw [Nat.cast_sub (by omega : p ≤ d)]
    have h' : 2 * (p : ℝ) ≤ d := by exact_mod_cast enough
    linarith
  have step : (↑((d-p) * 2^j) : ℝ)^(-a) ≤
      (1/2 : ℝ)^(-a) * (d : ℝ)^(-a) * ((2 : ℝ)^(-a))^j := by
    push_cast
    refine (rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_right hstep (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)) hneg).trans ?_
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by norm_num) dp.le,
      ← rpow_natCast_mul (by norm_num), mul_comm (j : ℝ) (-a), rpow_mul_natCast (by norm_num)]
  refine (coefficient_tail (by omega) hp conc hc (k j) n hn).trans ?_
  have hn0 : 0 ≤ n := by linarith
  refine (mul_le_mul_of_nonneg_left
    ((cost j).trans (mul_le_mul_of_nonneg_left step hd))
    (by positivity : 0 ≤ C / 2 * n ^ σ)).trans ?_
  exact le_of_eq (by ring)

theorem grid_at_height {σ C a D : ℝ} (pos : 2 ≤ p) (hp : Invariant p μ)
    (conc : Concentration μ σ C) (hc : 0 ≤ C)
    (hs : 0 ≤ σ) (ha : σ < a) (hd : 0 ≤ D) {d : ℕ} (enough : 2*p ≤ d)
    (near : ∀ m : ℕ, d-p ≤ m → ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ exp m ∧ 1 - ‖coefficient μ k‖ ≤ D * (m : ℝ)^(-a)) :
    ∃ l : ℕ, 0 < l ∧ (l : ℝ) ≤ exp d ∧
      μ.real {x | l • x ≠ 0} ≤ tailConstant σ a C D * (d : ℝ)^(σ-a) := by
  have w (j : ℕ) := near ((d-p) * 2^j) (Nat.le_mul_of_pos_right _ (by positivity))
  choose k hk size cost using w
  let u : ℕ → ℝ := fun j => (d : ℝ) * 2^j
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have dp' : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hpow (j : ℕ) : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have mono : Monotone u := fun _ _ hj => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) dp.le
  have large (j : ℕ) : 1 ≤ u j := one_le_mul_of_one_le_of_one_le dp' (hpow j)
  have grow : Tendsto u atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop dp
  have scale (j : ℕ) : (↑((p-1)*k j) : ℝ) ≤ exp (u j) := by
    have h : (↑(p-1) : ℝ) ≤ exp (p : ℝ) :=
      (Nat.cast_le.mpr (Nat.sub_le p 1)).trans
        (by linarith [add_one_le_exp (p : ℝ)])
    rw [Nat.cast_mul]
    refine (mul_le_mul h (size j) (by positivity) (exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_sub (by omega : p ≤ d)]
    unfold u
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr (hpow j))]
  have lpos (j : ℕ) : 0 < (p-1)*k j := Nat.mul_pos (by omega) (hk j)
  refine ⟨_, lpos 0, by simpa [u] using scale 0, ?_⟩
  have bound (j : ℕ) : depth u j ≤ (9 * (d : ℝ)) * (2 : ℝ)^j := by
    have h := large j
    unfold depth u
    unfold u at h
    rw [pow_succ]
    linarith
  refine (exponential_grid lpos mono large grow scale (by positivity) (by positivity)
    hs ha bound (decay_on_sequence pos hp conc hc hs ha hd enough k cost)).trans ?_
  unfold tailConstant
  rw [sub_eq_add_neg σ a, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add dp, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) dp.le]
  exact le_of_eq (by ring)

theorem denominator_tail {σ C a D : ℝ} (pos : 2 ≤ p) (hp : Invariant p μ)
    (hq : Invariant q μ) (principle : ConcentrationPrinciple p q σ C)
    (hc : 0 ≤ C) (hs : 0 ≤ σ) (ha : σ < a) (hd : 0 ≤ D)
    (near : ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ exp d ∧ 1 - ‖coefficient μ k‖ ≤ D * (d : ℝ)^(-a)) :
    ∀ᶠ d : ℕ in atTop, μ.real (outsideGrids d) ≤
      tailConstant σ a C D * (d : ℝ)^(σ-a) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp near
  filter_upwards [eventually_ge_atTop (m + 2*p)] with d h
  obtain ⟨l, hl, bound, mass⟩ := grid_at_height pos hp
    (frequency_lift hp hq principle) hc hs ha hd (d := d)
    (by omega) (fun j hj => hm j (by omega))
  refine (measureReal_mono ?_).trans mass
  intro x hx
  exact hx l hl bound

end ReturnEntropy
