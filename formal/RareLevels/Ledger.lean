import RareLevels.Units

/-! Express the charged gain for one of the two columns, including
its share of the single common row. -/

noncomputable section
namespace RareLevels.Two

def gain (u a f : ℝ) := f*((1+a)^(1-u)-1)

def mean (p q α t : ℝ) (wins : Bool) :=
  α^(1/p)*(if wins then t^(1/q) else 1-t^(1/q))

def linear (p q A α t s f m : ℝ) :=
  keep q A s (f/s) * mean p q α t false +
  keep q A s ((f+m)/s) * mean p q α t true

variable {p q A s α f m z : ℝ}

theorem mean_nonneg (hpq : p.HolderConjugate q) (hα : 0 < α)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (wins : Bool) :
    0 ≤ mean p q α t wins := by
  apply mul_nonneg (Real.rpow_nonneg hα.le _)
  split
  · exact Real.rpow_nonneg ht _
  · have h := Real.rpow_le_rpow ht ht' (one_div_nonneg.mpr hpq.symm.pos.le)
    rw [Real.one_rpow] at h
    exact sub_nonneg.mpr h

theorem gain_divided {a : ℝ} (ha : 0 < a) (u f : ℝ) :
    gain u a f = f*a*divided u a := by
  rw [gain,divided]
  field_simp

theorem linear_eq (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hs : 0 < s) (hα : 0 < α) (hf : 0 ≤ f) (hm : 0 ≤ m) (hz : 0 < z) :
    linear p q A α (rate p α s / z) s f m =
      unit p q A * α * (retained (1/q) (scaled p q A s f) *
        (rate p α s ^ (-(1/q))-z^(-(1/q))) +
        retained (1/q) (scaled p q A s (f+m))*z^(-(1/q))) := by
  unfold linear mean
  simp only [Bool.false_eq_true,if_false,if_true]
  rw [← mul_assoc,← mul_assoc (keep q A s ((f+m)/s)),
    retention_unit hpq ha hs hα hf,retention_unit hpq ha hs hα (add_nonneg hf hm)]
  have he := winner_factor (rate_pos p hα hs) hz (1/q)
  conv_rhs => rw [← he]
  ring

theorem ledger (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hs : 0 < s) (hα : 0 < α) (hf : 0 ≤ f) (hm : 0 ≤ m) (hz : 0 < z) :
    gain (1/q) (rate p α s) f + gain (1/q) z (m * (rate p α s / z)) -
      linear p q A α (rate p α s / z) s f m =
      unit p q A * (α * margin (1/q) (rate p α s) z
        (scaled p q A s f) (scaled p q A s (f+m))) := by
  rw [linear_eq hpq ha hs hα hf hm hz,gain_divided (rate_pos p hα hs),gain_divided hz]
  have hk := unit_pos hpq ha
  have h₁ : unit p q A * (α*scaled p q A s f) = f*rate p α s := by
    rw [scaled_weight hpq ha hs]
    field_simp
  have h₂ : unit p q A * (α*(scaled p q A s (f+m)-scaled p q A s f)) =
      m*(rate p α s/z)*z := by
    rw [same_mass hpq ha hs]
    field_simp
  unfold margin
  rw [← h₁,← h₂]
  ring

end RareLevels.Two
