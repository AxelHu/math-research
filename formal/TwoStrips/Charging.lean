import TwoStrips.OrbitLaw
import TwoStrips.Obstruction

/-!
# Charging bad sites to their individual squared distances

We count the overlap twice. The charge dominates one on a bad sample.
-/

open Real

namespace TwoStrips
noncomputable section

variable {P Q a L m d : ℕ} {x : ℝ}

def orbitGrid (P Q : ℕ) (x : ℝ) : GridValues :=
  fun i j => centered ((-(P : ℝ))^i * (-(Q : ℝ))^j * x)

theorem orbit_lifts (P Q : ℕ) (x : ℝ) :
    Lifts (-(P : ℤ)) (-(Q : ℤ)) x (orbitGrid P Q x) := by
  intro i j
  unfold orbitGrid centered
  push_cast
  exact ⟨-round ((-(P : ℝ))^i * (-(Q : ℝ))^j * x), by rw [Int.cast_neg]; ring⟩

def site (P Q i j : ℕ) (x : ℝ) : ℝ :=
  sqDist ((P : ℝ)^i * (Q : ℝ)^j * x)

theorem neg_power_cost (P i : ℕ) (x : ℝ) :
    sqDist ((-(P : ℝ))^i*x) = sqDist ((P : ℝ)^i*x) := by
  rcases Nat.even_or_odd i with h|h
  · rw [h.neg_pow]
  · rw [h.neg_pow, neg_mul, sqDist_neg]

theorem site_sq (P Q i j : ℕ) (x : ℝ) :
    orbitGrid P Q x i j ^ 2 = site P Q i j x := by
  change sqDist _ = sqDist _
  rw [mul_assoc, neg_power_cost, ← mul_assoc, mul_comm ((P : ℝ)^i), mul_assoc,
    neg_power_cost, ← mul_assoc, mul_comm ((Q : ℝ)^j)]

def rectangle (P Q S T : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (S+1), ∑ j ∈ Finset.range (T+1), site P Q i j x

theorem rectangle_nonneg (P Q S T : ℕ) (x : ℝ) : 0 ≤ rectangle P Q S T x := by
  unfold rectangle
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem site_le_rectangle {i j S T : ℕ} (hi : i ≤ S) (hj : j ≤ T) :
    site P Q i j x ≤ rectangle P Q S T x := by
  unfold rectangle
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => ∑ j ∈ Finset.range (T+1), site P Q i j x)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_range.mpr (show i < S+1 by omega)))
  exact Finset.single_le_sum (f := fun j => site P Q i j x)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))

def charge (P Q a L m : ℕ) (x : ℝ) : ℝ :=
  ((a : ℝ)+2)^2 * (rectangle P Q (L+4*m) (4*m) x + rectangle P Q (4*m) (L+4*m) x)

theorem charge_nonneg (P Q a L m : ℕ) (x : ℝ) : 0 ≤ charge P Q a L m x :=
  mul_nonneg (sq_nonneg _) (add_nonneg (rectangle_nonneg _ _ _ _ _) (rectangle_nonneg _ _ _ _ _))

theorem good_of_low_charge (h : charge P Q a L m x < 1) :
    GoodStrips a L m (orbitGrid P Q x) := by
  intro i j hij
  have hs : site P Q i j x ≤
      rectangle P Q (L+4*m) (4*m) x + rectangle P Q (4*m) (L+4*m) x := by
    rcases hij with h₁|h₂
    · exact le_add_of_le_of_nonneg (site_le_rectangle h₁.1 h₁.2) (rectangle_nonneg _ _ _ _ _)
    · exact le_add_of_nonneg_of_le (rectangle_nonneg _ _ _ _ _) (site_le_rectangle h₂.1 h₂.2)
  have ht := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hs (sq_nonneg ((a : ℝ)+2))) h
  rw [← site_sq, ← sq_abs (orbitGrid P Q x i j), ← mul_pow] at ht
  unfold Small
  rw [lt_div_iff₀ (by positivity), mul_comm]
  nlinarith

namespace OrbitLaw

variable {Ω : Type} [Fintype Ω] (μ : OrbitLaw P Q d Ω)

theorem mean_site (i j : ℕ) : μ.mean (site P Q i j) = μ.energy := by
  have h : CircleFunction (fun x => sqDist ((P : ℝ)^i*x)) := by
    simpa using sqDist_circle.scale ((P : ℤ)^i)
  unfold site energy
  simpa only [mul_assoc] using
    (μ.mean_Q h j).trans (μ.mean_P sqDist_circle i)

theorem mean_rectangle (S T : ℕ) :
    μ.mean (rectangle P Q S T) = ((S : ℝ)+1)*((T : ℝ)+1)*μ.energy := by
  unfold rectangle
  rw [μ.mean_sum (Finset.range (S+1))
    (fun i x => ∑ j ∈ Finset.range (T+1), site P Q i j x)]
  have h : ∀ i, μ.mean (fun x => ∑ j ∈ Finset.range (T+1), site P Q i j x) =
      ((T : ℝ)+1)*μ.energy := by
    intro i
    rw [μ.mean_sum (Finset.range (T+1)) (site P Q i)]
    simp [μ.mean_site]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem mean_charge (a L m : ℕ) :
    μ.mean (charge P Q a L m) =
      2*((a : ℝ)+2)^2 * ((L : ℝ)+4*m+1) * (4*(m : ℝ)+1) * μ.energy := by
  unfold charge
  rw [μ.mean_smul _ (fun x =>
      rectangle P Q (L+4*m) (4*m) x + rectangle P Q (4*m) (L+4*m) x),
    μ.mean_add (rectangle P Q (L+4*m) (4*m)) (rectangle P Q (4*m) (L+4*m)),
    μ.mean_rectangle, μ.mean_rectangle]
  push_cast
  ring

end OrbitLaw
end
end TwoStrips
