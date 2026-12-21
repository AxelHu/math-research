import CutOverlaps.QuotientProper

/-! The literal short-word test at f_w(0). The radius multiple
in the transfer from the coding point to this centre increases
by exactly one, since the projection is nonexpanding. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)


variable (u : Axis K) {a d : ℕ}

theorem line_projection : project u.val =
    (perpendicular (Submodule.span ℝ {u.val}) : Space K → Space K) := by
  funext x
  have h := split_plane (Submodule.span ℝ {u.val}) x
  rw [Submodule.starProjection_unit_singleton ℝ u.property] at h
  exact (eq_sub_iff_add_eq.mpr h).symm

theorem line_contraction (x y : Space K) :
    dist (project u.val x) (project u.val y) ≤ dist x y := by
  rw [line_projection,dist_eq_norm,dist_eq_norm,←map_sub]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (projection_size _))

def wordCentre (s : A → RatioMark K) (c : A → Space K) (w : Word A a) :=
  Natural.B s c a (extend w)

def test (d : ℕ) (t : ℝ) (w : Word A a) :=
  d ≤ Natural.L s a (extend w) ∧
    massAt (Natural.image r norm p) (project u.val) d (diameter K) (wordCentre s c w) ≤
      tolerance t

def credit (d : ℕ) (γ B : ℝ) (v : Axis K) (w : Word A a) :=
  if test p r norm v d (B*a) w then B*a
  else if test p r norm v d (γ*a) w then γ*a else 0

omit [Fintype A] [MeasurableSingletonClass A] in
theorem credit_late {w : Word A a} (short : Natural.L s a (extend w) < d) (γ B : ℝ) :
    credit p r norm d γ B u w = 0 := by
  simp [credit,test,not_le.mpr short]

theorem earns {x : Path A} (time : x ∉ late s a d)
    {t γ : ℝ} (scale : γ*a ≤ t*d)
    (light : Natural.code r norm x ∉ centres (Natural.image r norm p) (project u.val) d
      (diameter K+1) t) : test p r norm u d (γ*a) (block 0 a x) := by
  have clock : d ≤ Natural.L s a x := not_lt.mp time
  refine ⟨?_,?_⟩
  · unfold Natural.L
    rw [multiply_depends s _ (read_extend _)]
    exact clock
  have close : dist (project u.val (wordCentre s c (block 0 a x)))
      (project u.val (Natural.code r norm x)) ≤ period d := by
    rw [dist_comm,wordCentre,Natural.same_translation (read_extend _)]
    exact (line_contraction u _ _).trans ((Natural.error r norm x a).trans
      (tolerance_anti (Nat.cast_le.mpr clock)))
  refine le_trans (measureReal_mono ?_) ((not_lt.mp light).trans (tolerance_anti scale))
  intro y hy
  refine (dist_triangle _ (project u.val (wordCentre s c (block 0 a x))) _).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add hy close

open Finset

theorem test_mass (d : ℕ) (z : Space K) (a : ℕ) (t : ℝ) :
    (∑ w ∈ (univ.filter (compatible s c d u.val z)).filter
      (test (a := a) p r norm u d t), wordProb p w) ≤ tolerance t := by
  rw [mass_words]
  let S := {y : Path A | compatible s c d u.val z (block 0 a y) ∧
    test p r norm u d t (block 0 a y)}
  simp only [mem_filter,mem_univ,true_and]
  change p.law.real S ≤ _
  rcases S.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · rw [empty,measureReal_empty]
    exact (tolerance_pos _).le
  let C := project u.val (wordCentre s c (block 0 a x))
  have close : (2:ℝ)^d * dist C z ≤ 2*extent K+2 :=
    hx.1.resolve_left (not_lt.mpr hx.2.1)
  have cost := hx.2.2
  unfold massAt at cost
  rw [image_real p r norm (measurableSet_le ((meas_axis u).dist measurable_const)
    measurable_const)] at cost
  refine le_trans (measureReal_mono ?_) cost
  intro y hy
  change dist (sight r norm u.val y) C ≤ diameter K * period d
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^d by positivity)
  rw [mul_left_comm,TestGeometry.cancel_period,mul_one,diameter]
  have near := admitted r norm u z y hy.2.1 hy.1
  have e := dist_triangle_right (sight r norm u.val y) C z
  linarith only [close,near,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^d)]

end CutOverlaps.Dictionary.Past.Quotient
