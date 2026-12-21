import TerminalDensity.LocalAdd.Triple

/-! Affine normalization of the two input intervals and of the reflected output. -/

open MeasureTheory Set
noncomputable section
namespace TerminalDensity.LocalAdd

variable {A B m : ℝ → ℝ}

def pre (A : ℝ → ℝ) (a r : ℝ) : ℝ → ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun x => A (a - r*x))

def mid (m : ℝ → ℝ) (b r : ℝ) : ℝ → ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun y => m (b + (r/2)*y))

def post (B : ℝ → ℝ) (d r x : ℝ) : ℝ := 1 - B (d + r*x)

private theorem unit_band {f : ℝ → ℝ} (hf : Profile f) :
    Band ((Icc (0 : ℝ) 1).indicator f) where
  meas := hf.meas.indicator measurableSet_Icc
  nn x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      exact hf.nn x
    · rw [indicator_of_notMem hx]
  top x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      exact hf.top x
    · rw [indicator_of_notMem hx]
      exact zero_le_one
  out _ hx := indicator_of_notMem hx _

theorem pre_band (hA : Profile A) (a r : ℝ) : Band (pre A a r) :=
  unit_band (hA.comp (g := fun x => a - r*x) (by fun_prop))

theorem mid_band (hm : Profile m) (b r : ℝ) : Band (mid m b r) :=
  unit_band (hm.comp (g := fun y => b + (r/2)*y) (by fun_prop))

theorem post_profile (hB : Profile B) (d r : ℝ) : Profile (post B d r) :=
  hB.om.comp (g := fun x => d + r*x) (by fun_prop)

private theorem unit_cut {f g : ℝ → ℝ} (hout : ∀ x ∉ Icc (0 : ℝ) 1, f x = 0)
    (hin : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x) :
    (∫ x, f x) = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact setIntegral_congr_fun measurableSet_Icc (fun {x} hx => hin x hx)

private theorem pre_subst (f : ℝ → ℝ) (a r : ℝ) :
    r * (∫ x in (0 : ℝ)..1, f (a - r*x)) = ∫ x in (a-r)..a, f x := by
  simpa only [smul_eq_mul, mul_one, mul_zero, sub_zero] using
    intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1) f r a

private theorem mid_subst (f : ℝ → ℝ) (b r : ℝ) :
    (r/2) * (∫ y in (0 : ℝ)..1, f (b + (r/2)*y)) = ∫ y in b..b+r/2, f y := by
  simpa only [smul_eq_mul, mul_one, mul_zero, add_zero] using
    intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f (r/2) b

theorem pre_mass (hA : Profile A) (a r : ℝ) :
    r * mass (pre A a r) = prim A a - prim A (a-r) := by
  rw [hA.diff, ← pre_subst A a r]
  exact congrArg (r * ·) (unit_cut (pre_band hA a r).out
    (fun _ hx => indicator_of_mem hx _))

theorem mid_mass (hm : Profile m) (b r : ℝ) :
    (r/2) * mass (mid m b r) = prim m (b+r/2) - prim m b := by
  rw [hm.diff, ← mid_subst m b r]
  exact congrArg ((r/2) * ·) (unit_cut (mid_band hm b r).out
    (fun _ hx => indicator_of_mem hx _))

theorem post_block (hB : Profile B) (d r u h : ℝ) :
    r * block (post B d r) u h =
      r*h - (prim B (d+r*(u+h)) - prim B (d+r*u)) := by
  have he := intervalIntegral.smul_integral_comp_add_mul (a := u) (b := u+h)
    (fun z => 1 - B z) r d
  rw [smul_eq_mul, ← hB.om.diff, hB.om_diff, show d+r*(u+h)-(d+r*u) = r*h by ring] at he
  exact he

/-- The identity holds for signed interval integrals, including the zero-scale case. -/
theorem triple_rescale (A B m : ℝ → ℝ) (a b r : ℝ) :
    (r*(r/2)) * triple (pre A a r) (mid m b r) (post B (2*b-a) r) =
      ∫ x in (a-r)..a, ∫ y in b..b+r/2, A x * m y * (1 - B (2*y-x)) := by
  let F := fun x y : ℝ => A x * m y * (1 - B (2*y-x))
  have hu : triple (pre A a r) (mid m b r) (post B (2*b-a) r) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (a-r*x) (b+(r/2)*y) := by
    unfold triple
    apply unit_cut
    · intro x hx
      simp [pre, hx]
    intro x hx
    apply unit_cut
    · intro y hy
      simp [mid, hy]
    intro y hy
    simp only [pre, mid, post, F, indicator_of_mem hx, indicator_of_mem hy]
    rw [show 2*b-a+r*(x+y) = 2*(b+(r/2)*y)-(a-r*x) by ring]
  rw [hu, mul_assoc, ← intervalIntegral.integral_const_mul]
  calc
    _ = r * (∫ x in (0 : ℝ)..1, ∫ y in b..b+r/2, F (a-r*x) y) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      exact mid_subst (F (a-r*x)) b r
    _ = _ := pre_subst (fun x => ∫ y in b..b+r/2, F x y) a r

private def unitTriangle : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Ioc (0 : ℝ) 1 ∧ z.1 ∈ Ioc (0 : ℝ) z.2}

private theorem triangle_integral {F : ℝ × ℝ → ℝ}
    (hi : IntegrableOn F unitTriangle (volume.prod volume)) :
    (∫ z in unitTriangle, F z ∂volume.prod volume) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, F (x,y) := by
  have ht : MeasurableSet unitTriangle :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd))
  rw [← integral_indicator ht, integral_prod_symm _ ((integrable_indicator_iff ht).mpr hi),
    intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hy]
    change (∫ x, unitTriangle.indicator F (x,y)) = ∫ x in (0 : ℝ)..y, F (x,y)
    rw [intervalIntegral.integral_of_le hy.1.le, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [unitTriangle, Set.indicator, mem_setOf_eq, hy, true_and]
  · simp only [unitTriangle, Set.indicator, mem_setOf_eq, hy, false_and, if_false,
      integral_zero]

/-- The rescaled interaction is supported inside the ordered region when the two
input intervals are consecutive or separated and both lie in the unit interval. -/
theorem rectangle_le_triangle (hA : Profile A) (hB : Profile B) (hm : Profile m)
    {a b r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hab : a ≤ b) (htop : b+r/2 ≤ 1) :
    (∫ x in (a-r)..a, ∫ y in b..b+r/2, A x * m y * (1 - B (2*y-x))) ≤
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, A x * m y * (1 - B (2*y-x)) := by
  let F := fun z : ℝ × ℝ => A z.1 * m z.2 * (1 - B (2*z.2-z.1))
  have hsub : Ioc (a-r) a ×ˢ Ioc b (b+r/2) ⊆ unitTriangle := by
    intro z hz
    have hx : z.1 ∈ Ioc (a-r) a := hz.1
    have hy : z.2 ∈ Ioc b (b+r/2) := hz.2
    exact ⟨⟨lt_of_le_of_lt ((hr.trans hra).trans hab) hy.1, hy.2.trans htop⟩,
      lt_of_le_of_lt (sub_nonneg.mpr hra) hx.1, hx.2.trans (hab.trans hy.1.le)⟩
  have hnn (z : ℝ × ℝ) : 0 ≤ F z :=
    mul_nonneg (mul_nonneg (hA.nn z.1) (hm.nn z.2)) (hB.om.nn _)
  have hi : IntegrableOn F unitTriangle (volume.prod volume) := by
    have ht : unitTriangle ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      intro z hz
      exact ⟨⟨hz.2.1.le, hz.2.2.trans hz.1.2⟩, hz.1.1.le, hz.1.2⟩
    have harg : Measurable (fun z : ℝ × ℝ => 2*z.2-z.1) := by fun_prop
    have hmeas : Measurable F :=
      ((hA.meas.comp measurable_fst).mul (hm.meas.comp measurable_snd)).mul
        (hB.om.meas.comp harg)
    refine IntegrableOn.of_bound
      ((measure_mono ht).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
      hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn z)]
    exact (mul_le_of_le_one_right (mul_nonneg (hA.nn _) (hm.nn _)) (hB.om.top _)).trans
      ((mul_le_of_le_one_right (hA.nn _) (hm.top _)).trans (hA.top _))
  have hle := setIntegral_mono_set hi (Filter.Eventually.of_forall hnn) hsub.eventuallyLE
  rw [setIntegral_prod F (hi.mono_set hsub), triangle_integral hi] at hle
  simp_rw [intervalIntegral.integral_of_le (sub_le_self a hr),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right (a := b) (div_nonneg hr zero_le_two))]
  exact hle

theorem triple_rescale_le_triangle (hA : Profile A) (hB : Profile B) (hm : Profile m)
    {a b r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hab : a ≤ b) (htop : b+r/2 ≤ 1) :
    (r*(r/2)) * triple (pre A a r) (mid m b r) (post B (2*b-a) r) ≤
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, A x * m y * (1 - B (2*y-x)) := by
  rw [triple_rescale]
  exact rectangle_le_triangle hA hB hm hr hra hab htop

end TerminalDensity.LocalAdd
