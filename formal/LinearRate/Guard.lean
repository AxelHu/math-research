import LinearRate.Small
import LinearRate.CutLines
import LinearRate.Risk

/-! Comparison with the finite-rank coefficient through the two affine
bounds. Only the large potentials in ranks two, three and four remain. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X] [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

def adjusted (d : ℕ) : ℝ := effective d / 2

theorem adjusted_pos {d : ℕ} (h : 2 ≤ d) : 0 < adjusted d :=
  div_pos (effective_pos h) (by norm_num)

theorem affine_contraction (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤)
    (hr : risk ((D.dim ⊤ : ℝ) / effective (D.dim ⊤)) (meanCut D μ) ≤
      max (lineOne (meanCut D μ)) (lineTwo (meanCut D μ))) :
    potential D (op.uncross μ) ≤ 9 * potential D μ /
      (3 + root (adjusted (D.dim ⊤)) (potential D μ))^2 := by
  have hp : 0 < D.dim ⊤ := by omega
  have hd' : 0 < (D.dim ⊤ : ℝ) := Nat.cast_pos.mpr hp
  have ha := effective_pos h
  have he : (D.dim ⊤ : ℝ) / effective (D.dim ⊤) * meanCut D μ =
      potential D μ / adjusted (D.dim ⊤) := by
    unfold meanCut adjusted
    field_simp
  have hh := (mul_le_mul_of_nonneg_left hr hd'.le).trans (affine_bounds D op μ hd hp)
  rw [risk, he, mul_sub, mean_mul D μ hp, ← mul_div_assoc,
    mul_left_comm (D.dim ⊤ : ℝ) 9, mean_mul D μ hp] at hh
  unfold root
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem regular_contraction (hd : Measurable D.dim) (h : 3 ≤ D.dim ⊤)
    (h3 : D.dim ⊤ = 3 → potential D μ ≤ 3/4)
    (h4 : D.dim ⊤ = 4 → potential D μ ≤ 7/5) :
    potential D (op.uncross μ) ≤ 9 * potential D μ /
      (3 + root (adjusted (D.dim ⊤)) (potential D μ))^2 := by
  have hp : 0 < D.dim ⊤ := by omega
  have hd' : 0 < (D.dim ⊤ : ℝ) := Nat.cast_pos.mpr hp
  have hm := mean_mul D μ hp
  have h2 : 2 ≤ D.dim ⊤ := by omega
  have ha := effective_pos h2
  have hc := div_pos hd' ha
  rcases le_total (meanCut D μ) (1/4) with hs | hs
  · apply small_contraction D op μ hd h2
    linarith only [hm, mul_le_mul_of_nonneg_left hs hd'.le, effective_ge_three h, ha]
  apply affine_contraction D op μ hd h2
  rcases eq_or_ne (D.dim ⊤) 3 with e3 | e3
  · have hu : meanCut D μ ≤ 1/2 := by
      rw [e3, Nat.cast_ofNat] at hm
      linarith only [hm, h3 e3]
    exact le_max_of_le_left (risk_three hc ((div_le_iff₀ ha).mpr (effective_ge_three h)) hs hu)
  have hge4 : 4 ≤ D.dim ⊤ := by omega
  rcases eq_or_ne (D.dim ⊤) 4 with e4 | e4
  · have hu : meanCut D μ ≤ 7/10 := by
      rw [e4, Nat.cast_ofNat] at hm
      linarith only [hm, h4 e4]
    exact le_max_of_le_left (risk_four hc ((div_le_iff₀ ha).mpr (effective_ge_four hge4)) hs hu)
  exact risk_five hc ((div_le_iff₀ ha).mpr (effective_ge_five (by omega))) hs
    (mean_le D op μ hd hp)

include op in
theorem side_square_total (hd : Measurable D.dim) (E : ℕ → Set (X × X))
    (he : ∀ i, MeasurableSet (E i))
    (hc : ∀ z, ∑ i ∈ indices D, bit (E i) z = deficit D z.1 z.2) :
    sideSquare D μ E ≤ potential D μ ^ 2 := by
  have hs := side_total D op μ hd E he hc
  have hu (i : ℕ) (hi : i ∈ indices D) :
      (pairLaw μ).real (E i)^2 ≤ (pairLaw μ).real (E i) * potential D μ := by
    have hh : (pairLaw μ).real (E i) ≤ potential D μ :=
      (single_le_sum (f := fun j => (pairLaw μ).real (E j))
        (fun _ _ => ENNReal.toReal_nonneg) hi).trans_eq hs
    rw [sq]
    exact mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg
  have hh := sum_le_sum hu
  rw [← sum_mul, hs, ← sq] at hh
  exact hh

theorem rank_two_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    potential D (op.uncross μ) ≤
      potential D μ * (1 - Real.sqrt (potential D μ) + potential D μ / 2) := by
  have hl := side_square_total D op μ hd _ (reaches_measurable D op hd) (count_reaches D)
  have hr := side_square_total D op μ hd _ (ends_measurable D op hd) (count_ends D)
  have hv := potential_nonneg D μ
  have hc := finite_charge_tangent D op μ hd
    (by positivity : 0 ≤ 3/2 * Real.sqrt (potential D μ))
  rw [h, effective_two, mul_pow, pow_succ (Real.sqrt (potential D μ)) 2, Real.sq_sqrt hv] at hc
  linarith only [hl, hr, hc, charge_energy D op μ hd, energy_le D μ, two_replacements D op μ hd]

theorem rank_two_small (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : potential D μ ≤ 1/2) :
    potential D (op.uncross μ) ≤ 9 * potential D μ /
      (3 + root (adjusted (D.dim ⊤)) (potential D μ))^2 := by
  let v := potential D μ
  let x := Real.sqrt v
  have hv : 0 ≤ v := potential_nonneg D μ
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have he : x^2 = v := Real.sq_sqrt hv
  have hx' : x ≤ 3/4 := by
    have hv' : v ≤ 1/2 := hs
    nlinarith only [hx, hv', he]
  have hh : x^2 + 2*x - 2 ≤ 0 := by
    have hv' : v ≤ 1/2 := hs
    linarith only [he, hx', hv']
  have hc : (1-x+v/2)*(3+3/2*x)^2 ≤ 9 := by
    rw [← he]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hh]
  have hr : root (adjusted (D.dim ⊤)) v = 3/2*x := by
    rw [root, adjusted, h, effective_two, show v/(8/9/2) = (3/2:ℝ)^2 * v by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/2)]
  change potential D (op.uncross μ) ≤ 9*v/(3+root (adjusted (D.dim ⊤)) v)^2
  rw [hr, le_div_iff₀ (by positivity)]
  have hbase : potential D (op.uncross μ) ≤ v * (1-x+v/2) := rank_two_step D op μ hd h
  linarith only [mul_le_mul_of_nonneg_right hbase (sq_nonneg (3+3/2*x)),
    mul_le_mul_of_nonneg_left hc hv]

end LinearRate
