import LocalPollard.PhaseFoldInterval

/-! Both marginals and the entire triple integral split into full and final cells. -/

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.PhaseFold

open Arc PeriodicScore

variable {P Q T : ℝ → ℝ} {n : ℕ} {r θ : ℝ}

def phase (T : ℝ → ℝ) (r t : ℝ) : ℝ := T (r*t)

theorem phase_profile (ht : Profile T) : Profile (phase T r) :=
  ht.comp (g := fun t => r*t) (measurable_const.mul measurable_id)

theorem phase_periodic (ft : Function.Periodic T r) : Function.Periodic (phase T r) 1 := by
  intro x
  rw [phase, mul_add, mul_one, ft, phase]

theorem mass_split (hp : Band P) (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : (n+θ)*r = 1) :
    mass P = splitMass θ r (mean (bulk P r n)) (mean (extra P r n θ)) := by
  have he := fold hp.toProfile one (fun _ => rfl) hθ hr
  rw [hp.mass_eq]
  simpa only [mean, mul_one, splitMass] using he

private theorem integral_band (hp : Band P) (f : ℝ → ℝ) :
    (∫ x, P x * f x) = ∫ x in (0 : ℝ)..1, P x * f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply Eq.symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [hp.out x hx, zero_mul]

def slice (Q T : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, Q y * T (x+y)

theorem slice_profile (hq : Profile Q) (ht : Profile T) : Profile (slice Q T) := by
  have he : slice Q T = row (fun _ => 1) Q T := by
    ext x
    simp only [slice, row, one_mul]
  rw [he]
  exact row_profile one hq ht

theorem slice_periodic (Q : ℝ → ℝ) (ft : Function.Periodic T r) :
    Function.Periodic (slice Q T) r := by
  intro x
  unfold slice
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [add_right_comm x, ft]

private theorem slice_formula (hq : Profile Q) (ht : Profile T) (ft : Function.Periodic T r)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : (n+θ)*r = 1) (P : ℝ → ℝ) (x : ℝ) :
    P x * slice Q T (r*x) =
      (1-θ*r)*row P (bulk Q r n) (phase T r) x +
      r*row P (extra Q r n θ) (phase T r) x := by
  have hg := ht.comp (g := fun y => r*x+y) (measurable_const.add measurable_id)
  have fg : Function.Periodic (fun y => T (r*x+y)) r := by
    intro t
    dsimp only
    rw [← add_assoc, ft]
  have he := fold hq hg fg hθ hr
  change P x * mean (fun y => Q y * T (r*x+y)) = _
  rw [he, mul_add, mul_left_comm (P x) (1-θ*r), mul_left_comm (P x) r]
  simp only [row, phase, mul_add, mul_assoc, intervalIntegral.integral_const_mul, mean]

private theorem nested_fold (hp : Profile P) (hq : Profile Q) (ht : Profile T)
    (ft : Function.Periodic T r) (hn : 0 < (n : ℝ))
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : (n+θ)*r = 1) :
    mean (fun t => P t * slice Q T (r*t)) =
      (1-θ*r)*cost P (bulk Q r n) (phase T r) +
      r*cost P (extra Q r n θ) (phase T r) := by
  have hb := row_profile hp (bulk_profile (r := r) hq hn) (phase_profile (r := r) ht)
  have he := row_profile hp (extra_profile (r := r) (θ := θ) (n := n) hq) (phase_profile (r := r) ht)
  simp_rw [mean, slice_formula hq ht ft hθ hr]
  rw [intervalIntegral.integral_add ((hb.ii _ _).const_mul _) ((he.ii _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

theorem cost_split (hp : Band P) (hq : Band Q) (ht : Profile T)
    (ft : Function.Periodic T r) (hn : 0 < (n : ℝ))
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : (n+θ)*r = 1) :
    let p := bulk P r n
    let x := extra P r n θ
    let q := bulk Q r n
    let y := extra Q r n θ
    let a := phase T r
    triple P Q T =
      (1-θ*r)*((1-θ*r)*cost p q a + r*cost p y a) +
      r*((1-θ*r)*cost x q a + r*cost x y a) := by
  have he : triple P Q T = mean (fun x => P x * slice Q T x) := by
    unfold triple mean slice
    simp_rw [mul_assoc, integral_const_mul, integral_band hq, integral_band hp]
  rw [he, fold hp.toProfile (slice_profile hq.toProfile ht) (slice_periodic Q ft) hθ hr,
    nested_fold (bulk_profile hp.toProfile hn) hq.toProfile ht ft hn hθ hr,
    nested_fold (extra_profile hp.toProfile) hq.toProfile ht ft hn hθ hr]

end LocalPollard.PhaseFold
