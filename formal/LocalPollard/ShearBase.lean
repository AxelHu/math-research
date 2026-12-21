import LocalPollard.Full

/-! Translate the entire double mesh while retaining the original support of both inputs. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q : ℝ → ℝ} {h y : ℝ} {n : ℕ}

/-- The inverse images of the double mesh cover the unit interval for every shift
in that interval. A function supported in the unit interval incurs no boundary term. -/
theorem shear_sum (hp : Integrable P)
    (hs : ∀ x ∉ Icc (0 : ℝ) 1, P x = 0)
    (he : (n : ℝ)*h = 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∑ i ∈ Finset.range (2*n), block P (i*h-y) h = mass P := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i : ℝ)*h-y) (n := 2*n) (f := P) (μ := volume)
    (fun _ _ => hp.intervalIntegrable)
  have hlast : ((2*n : ℕ) : ℝ)*h = 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, he, mul_one]
  have hstep (i : ℕ) : ((i+1 : ℕ) : ℝ)*h-y = i*h-y+h := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    ring
  simp only [hstep, Nat.cast_zero, zero_mul, zero_sub, hlast] at hsum
  change (∑ i ∈ Finset.range (2*n), ∫ x in i*h-y..i*h-y+h, P x) = ∫ x, P x
  rw [hsum, intervalIntegral.integral_of_le (by linarith : -y ≤ 2-y),
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  apply hs x
  intro hu
  exact hx ⟨(neg_nonpos.mpr hy.1).trans hu.1, hu.2.trans (by linarith [hy.2])⟩

/-- Same-cell pairs lie in the displacement window, also for the translated mesh. -/
theorem shear_cross_le (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (he : (n : ℝ)*h = 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (∑ i ∈ Finset.range (2*n), block P (i*h-y) h * block Q (i*h-y) h) ≤
      ∫ t in -h..h, cross P Q t := by
  have hi := near_product_int hp hq hh (cap_one hq hh)
  have hs : ∀ x ∉ Icc (0 : ℝ) 1, P x * nearAvg Q h x = 0 := fun x hx => by
    rw [hp.out x hx, zero_mul]
  rw [integral_cross hp hq]
  change _ ≤ mass (fun x => P x * nearAvg Q h x)
  rw [← shear_sum hi hs he hy]
  refine Finset.sum_le_sum fun i _ => ?_
  let u := (i : ℝ)*h-y
  change (∫ x in u..u+h, P x) * block Q u h ≤ ∫ x in u..u+h, P x * nearAvg Q h x
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh.le)
    ((hp.ii _ _).mul_const _) hi.intervalIntegrable
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hp.nn x)
  exact intervalIntegral.integral_mono_interval (by linarith [hx.2])
    (le_add_of_nonneg_right hh.le) (by linarith [hx.1]) (ae_of_all _ hq.nn) (hq.ii _ _)

/-- A cell contributes no more than its local cost plus the normalized
same-cell overlap with the complement of the second input. -/
theorem shear_arith {p w k d c : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hk : 0 < k)
    (hc : 0 ≤ c) (hl : k-w ≤ c) (hd : d ≤ p) (hu : d ≤ k) :
    d ≤ c + p*w/k := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hk]
  rcases le_total k w with h | h
  · exact mul_le_mul (sub_le_self d hc |>.trans hd) h hk.le hp
  rcases le_total p k with h' | h'
  · nlinarith only [mul_le_mul_of_nonneg_right (sub_le_sub hd hl) hk.le,
      mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
  · have hz : d-c ≤ w := by linarith only [hu, hl]
    exact (mul_le_mul_of_nonneg_right hz hk.le).trans (by
      rw [mul_comm w]
      exact mul_le_mul_of_nonneg_right h' hw)

end LocalPollard
