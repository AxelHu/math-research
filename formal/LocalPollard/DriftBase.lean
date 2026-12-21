import LocalPollard.Periodic

/-! The contribution of a fractional final period after an affine change of phase. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.Drift

open Arc
variable {P T : ℝ → ℝ} {p a t u k e h : ℝ} {n : ℕ}

def input (P : ℝ → ℝ) (k u : ℝ) : ℝ → ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun x => P (u+k*x))

def output (T : ℝ → ℝ) (k u z : ℝ) : ℝ := T (2*u+k*z)

theorem input_band (hp : Profile P) (k u : ℝ) : Band (input P k u) := by
  have hf := hp.comp (g := fun x => u+k*x) (by fun_prop)
  refine ⟨⟨hf.meas.indicator measurableSet_Ioc, indicator_nonneg (fun x _ => hf.nn x), ?_⟩,?_⟩
  · intro x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [input, indicator_of_mem hx]
      exact hf.top x
    rw [input, indicator_of_notMem hx]
    exact zero_le_one
  · intro x hx
    exact indicator_of_notMem (show x ∉ Ioc (0 : ℝ) 1 from
      fun h => hx ⟨h.1.le,h.2⟩) _

theorem output_profile (ht : Profile T) (k u : ℝ) : Profile (output T k u) :=
  ht.comp (g := fun z => 2*u+k*z) (by fun_prop)

/-- The scale need not be an integer. The last short interval is at the original phase. -/
theorem partial_period (hp : Profile P) (fp : Function.Periodic P 1)
    (hk : k = n + e) (u : ℝ) :
    k * (∫ x in (0 : ℝ)..1, P (u+k*x)) =
      n * (∫ x in (0 : ℝ)..1, P x) + ∫ x in u..u+e, P x := by
  have hi := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) P k u
  rw [smul_eq_mul, mul_zero, add_zero, mul_one, hk, ← add_assoc] at hi
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => u+(i : ℝ)) (n := n) (f := P) (μ := volume) (fun _ _ => hp.ii _ _)
  have ht (i : ℕ) : u + ((i+1 : ℕ) : ℝ) = (u+i)+1 := by
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
  simp only [ht, Nat.cast_zero, add_zero, full_period hp fp, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  have he : (∫ x in (u+n)..u+n+e, P x) = ∫ x in u..u+e, P x := by
    have hf : Function.Periodic P (n : ℝ) := by simpa using fp.nat_mul n
    rw [add_right_comm u (n : ℝ) e, ← intervalIntegral.integral_comp_add_right P (n : ℝ)]
    exact intervalIntegral.integral_congr fun {x} _ => hf x
  rw [hk, hi, ← intervalIntegral.integral_add_adjacent_intervals
    (hp.ii u (u+n)) (hp.ii (u+n) (u+n+e)), he, hs]

theorem input_mass (hp : p ∈ Icc (0 : ℝ) 1) (hk : k = n + e)
    (he : 0 ≤ e) (hu : 0 ≤ u) (hv : u+e ≤ p) :
    k * mass (input (arc p p) k u) = n*p + e := by
  have ht : (∫ x in u..u+e, arc p p x) = e := by
    calc
      _ = ∫ _x in u..u+e, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        rw [uIoc_of_le (le_add_of_nonneg_right he)]
        refine ae_of_all _ fun x hx => ?_
        have hxp := hx.2.trans hv
        rw [input_arc hp (show x ∈ Ioc (0 : ℝ) 1 from ⟨hu.trans_lt hx.1,hxp.trans hp.2⟩),
          gate, if_pos hxp]
      _ = e := by simp
  rw [mass, input, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    partial_period (arc_profile p p) (arc_periodic p p) hk u, arc_mass hp, ht]

/-- A window covering at least a full period sees the full arc mass divided by the scale. -/
theorem output_tested (ha : a ∈ Icc (0 : ℝ) 1) (t u : ℝ)
    (hk : 0 < k) (hl : 1 ≤ k*h) {b : ℝ} (hb : k*(b*h) ≤ a) :
    Tested (output (arc a t) k u) h b := by
  intro v _ _
  have hi := intervalIntegral.smul_integral_comp_add_mul (a := v) (b := v+h)
    (arc a t) k (2*u)
  rw [smul_eq_mul, mul_add, ← add_assoc] at hi
  apply le_of_mul_le_mul_left _ hk
  unfold block output
  rw [hi]
  refine hb.trans ?_
  have hf := arc_profile a t
  refine (arc_full ha t (2*u+k*v)).symm.le.trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl
    (le_add_of_nonneg_right zero_le_one) (add_le_add_right hl _)
    (ae_of_all _ hf.nn) (hf.ii _ _)

end LocalPollard.Drift
