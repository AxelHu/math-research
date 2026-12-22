import CutOverlaps

/-!
# Interval theorem, with the limit and the law written out

The two-sided law is stationary with positive letters. Its independent
splice is absolutely continuous with respect to the actual law.
The only dynamical assumptions in `stationary` and `iid` are on the
original maps and their fixed points. See also the direct tests for a
common coordinate below.
-/

noncomputable section
open Filter Topology Set MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components

namespace IntervalCheck
open scoped Classical

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A]

def Statement (f : A → ℝ → ℝ) (p : Process A) : Prop :=
  let Y (w : Path A) : ℝ := limUnder atTop (fun n => composeMaps f n w 0)
  let χ := ∫ w, -Real.log |deriv (f (w 0)) (Y (shift 1 w))| / Real.log 2 ∂p.law
  (∀ w, Tendsto (fun n => composeMaps f n w 0) atTop (𝓝 (Y w))) ∧
  Measurable Y ∧ 0 < χ ∧
  ∃ R : ℝ, Tendsto (fun n : ℕ => entropyOf p (originalLabel f (Icc 0 1) n) / (n:ℝ))
      atTop (𝓝 R) ∧
    Ball.Hausdorff (p.law.map Y) (min 1 (R / χ))

theorem stationary (f : A → ℝ → ℝ)
    (inv : ∀ i, MapsTo (f i) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) (Icc 0 1))
    (der : ∀ i, ∀ x ∈ Icc 0 1, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1)
    (moves : ¬ ∃ x ∈ Icc (0:ℝ) 1, ∀ i, f i x = x)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ j : ℤ, μ.map (shift j) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i}) :
    Statement f ⟨μ,inferInstance,stat,cut⟩ := by
  exact Line.interval_target f ⟨inv,smooth,der⟩ moves ⟨μ,inferInstance,stat,cut⟩ positive

theorem iid (f : A → ℝ → ℝ)
    (inv : ∀ i, MapsTo (f i) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) (Icc 0 1))
    (der : ∀ i, ∀ x ∈ Icc 0 1, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1)
    (moves : ¬ ∃ x ∈ Icc (0:ℝ) 1, ∀ i, f i x = x)
    (ν : Measure A) [IsProbabilityMeasure ν] (positive : ∀ i, 0 < ν.real {i}) :
    Statement f (Line.bernoulli ν) :=
  Line.Interval.independent ⟨inv,smooth,der⟩ moves ν positive

/-- Positive vector on a finite set. The fixed probability lives
on the closed interval. Balls are taken in the ambient real line. -/
theorem probability_vector {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ → ℝ)
    (inv : ∀ i, MapsTo (f i) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) (Icc 0 1))
    (der : ∀ i, ∀ x ∈ Icc 0 1, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1)
    (moves : ¬ ∃ x ∈ Icc (0:ℝ) 1, ∀ i, f i x = x)
    (q : B → ℝ) (pos : ∀ i, 0 < q i) (total : ∑ i, q i = 1) :
    let Fixed := fun μ : Measure Line.segment =>
      μ = ∑ i, ENNReal.ofReal (q i) • μ.map
        (fun x : Line.segment => (⟨f i x,inv i x.property⟩ : Line.segment))
    (∃! μ : Measure Line.segment, IsProbabilityMeasure μ ∧ Fixed μ) ∧
    ∀ μ : Measure Line.segment, IsProbabilityMeasure μ → Fixed μ →
      let χ := ∑ i, q i * ∫ x, -Real.log |deriv (f i) x| / Real.log 2 ∂μ
      let mass := fun (n : ℕ) (P : Line.segment → ℝ) =>
        ∑ w : Word B n with (fun x : Line.segment => composeMaps f n (extend w) x) = P,
          ∏ j, q (w j)
      let maps := fun (n : ℕ) => Finset.univ.image (fun w : Word B n =>
        fun x : Line.segment => composeMaps f n (extend w) x)
      let H := fun n => ∑ P ∈ maps n, mass n P * (-Real.log (mass n P) / Real.log 2)
      0 < χ ∧ ∃ R : ℝ, Tendsto (fun n : ℕ => H n / (n:ℝ)) atTop (𝓝 R) ∧
        Ball.Hausdorff (μ.map (Subtype.val : Line.segment → ℝ)) (min 1 (R / χ)) :=
  Line.Iid.vector ⟨inv,smooth,der⟩ moves q pos total

theorem simultaneous (f : A → ℝ → ℝ)
    (inv : ∀ i, MapsTo (f i) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) (Icc 0 1))
    (der : ∀ i, ∀ x ∈ Icc 0 1, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1)
    (h : ℝ → ℝ) (m b : A → ℝ)
    (contract : ∀ i, 0 < |m i| ∧ |m i| < 1)
    (C : ℝ) (pos : 0 < C)
    (upper : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, dist (h x) (h y) ≤ C * dist x y)
    (lower : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, dist x y ≤ C * dist (h x) (h y))
    (conj : ∀ i, ∀ x ∈ Icc 0 1, h (f i x) = m i * h x + b i)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ j : ℤ, μ.map (shift j) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i}) :
    Statement f ⟨μ,inferInstance,stat,cut⟩ := by
  let q : Line.Chart f := ⟨h,m,contract,C,pos,
    fun hx hy => upper _ hx _ hy,fun hx hy => lower _ hx _ hy,by
      intro i x hx
      rw [conj i _ hx,conj i _ Line.origin]
      ring⟩
  exact Line.straight ⟨inv,smooth,der⟩ q ⟨μ,inferInstance,stat,cut⟩ positive

theorem similarities (m b : A → ℝ)
    (inv : ∀ i, MapsTo (fun x => m i * x + b i) (Icc 0 1) (Icc 0 1))
    (contract : ∀ i, 0 < |m i| ∧ |m i| < 1)
    (p : Process A) (hp : p.Positive) :
    Statement (fun i x => m i * x + b i) p :=
  Line.affine m b inv contract p hp

theorem independent (m b : A → ℝ)
    (inv : ∀ i, MapsTo (fun x => m i * x + b i) (Icc 0 1) (Icc 0 1))
    (contract : ∀ i, 0 < |m i| ∧ |m i| < 1)
    (ν : Measure A) [IsProbabilityMeasure ν] (positive : ∀ i, 0 < ν.real {i}) :
    Statement (fun i x => m i * x + b i) (Line.bernoulli ν) :=
  similarities m b inv contract _ (Line.bernoulli_positive ν positive)

/-- One family of periodic points per letter. The exponent sets
may differ. No coordinate or nontrivial separation is supplied. -/
theorem periodic (f : A → ℝ → ℝ)
    (inv : ∀ i, MapsTo (f i) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) (Icc 0 1))
    (der : ∀ i, ∀ x ∈ Icc 0 1, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1)
    (i j : A) (c : ℝ) (hc : c ∈ Icc 0 1) (fixed : f i c = c) (moves : f j c ≠ c)
    (readings : ∀ k,
      let P := if f k c = c then f j ∘ f k else f k
      ∃ d : ℝ, ∃ᶠ n : ℕ in atTop, ∃ x ∈ Icc (0:ℝ) 1,
        ((f i)^[n] ∘ P) x = x ∧
        |deriv ((f i)^[n] ∘ P) x| = |deriv (f i) c| ^ n * d)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ t : ℤ, μ.map (shift t) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ k : A, 0 < μ.real {w | w 0 = k}) :
    Statement f ⟨μ,inferInstance,stat,cut⟩ := by
  have tests : Line.Tests f i j c := by
    intro k
    have pk := readings k
    dsimp only at pk
    constructor
    · intro h
      rw [if_neg h] at pk
      exact pk
    intro h
    rw [if_pos h] at pk
    exact pk
  exact tests.formula ⟨inv,smooth,der⟩ hc fixed moves ⟨μ,inferInstance,stat,cut⟩ positive

#print axioms stationary
#print axioms iid
#print axioms probability_vector
#print Ball.Exact
#print Process.Positive
#print originalLabel
#print Line.Period.Pairs
#print Line.Period.Signature
#print axioms Line.interval_target
#print axioms Line.Interval.finiteAngles
#print axioms Line.Interval.swap_pair_iff
#print axioms Line.Period.coincidence_iff
#print axioms Line.Period.failure
#print axioms periodic
#print axioms Line.periodic_iff
#print axioms Line.Tests.straighten
#print axioms Line.Chart.analytic_replacement
#print Line.Repeated
#print Line.Tests
#check Line.periodic_iff
#check Line.Chart.analytic_replacement
#check Line.Tests.no_angles
#print axioms simultaneous
#print axioms similarities
#print axioms independent
#print Line.Target
#print Line.Interval
#print Line.Conclusion
#print Line.Chart
#print Line.bernoulli
#print Ball.Hausdorff
#check Line.no_angles
#check Line.Frame.fixed_deviation
#check Line.Frame.location
#check Line.Frame.angle_price
#print axioms Line.Chart.no_angles
#check Line.Chart.no_angles
#check Line.possible_failure
#check Line.reduction

/-- No Lipschitz constant, injectivity or restriction on the affine
coefficients is required in the analytic alternative. -/
def Affine (f : A → ℝ → ℝ) : Prop :=
  ∃ (h : ℝ → ℝ) (a b : A → ℝ), AnalyticOnNhd ℝ h Line.segment ∧
    (∀ x ∈ Line.segment, deriv h x ≠ 0) ∧
    ∀ i, ∀ x ∈ Line.segment, h (f i x) = a i * h x + b i

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem chart_of_affine {f : A → ℝ → ℝ} (s : Line.Interval f)
    (coord : Affine f) : Nonempty (Line.Chart f) := by
  obtain ⟨h,a,b,an,nz,eq⟩ := coord
  have reg : Line.Swap.Regular h := ⟨an,nz⟩
  obtain ⟨lo,hi,pl,ph,bounds⟩ := reg.bounds
  have size (i : A) : 0 < |a i| ∧ |a i| < 1 := by
    obtain ⟨x,hx,fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
      (s.analytic i).continuousOn zero_le_one (s.forward i)
    have lhs := ((an _ (s.forward i hx)).differentiableAt.hasDerivAt).comp x
      (s.analytic i _ hx).differentiableAt.hasDerivAt
    have rhs := (((an _ hx).differentiableAt.hasDerivAt).const_mul (a i)).add_const (b i)
    have unique : UniqueDiffWithinAt ℝ Line.segment x := uniqueDiffOn_Icc_zero_one _ hx
    have e := UniqueDiffWithinAt.eq_deriv Line.segment unique lhs.hasDerivWithinAt
      (rhs.hasDerivWithinAt.congr_of_mem (eq i) hx)
    rw [fix.eq,mul_comm (a i)] at e
    rw [←mul_left_cancel₀ (nz x hx) e]
    exact s.slope i x hx
  refine ⟨⟨h,a,size,max hi lo⁻¹,ph.trans_le (le_max_left _ _),?_,?_,?_⟩⟩
  · intro x y hx hy
    exact (bounds x hx y hy).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · intro x y hx hy
    exact (le_inv_mul_iff₀ pl |>.mpr (bounds x hx y hy).1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  intro i x hx
  rw [eq i x hx,eq i 0 Line.origin]
  ring

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem periodic_equivalences {f : A → ℝ → ℝ} (s : Line.Interval f)
    {i j : A} {c : ℝ} (hc : c ∈ Line.segment) (fixed : f i c = c) (moves : f j c ≠ c) :
    (Nonempty (Line.Chart f) ↔ Line.Tests f i j c) ∧
    (Line.Tests f i j c ↔ Affine f) ∧
    (Affine f ↔ ∀ k, Line.Period.Pairs (f i) (Line.Period.tail f j c k) c) := by
  have test := Line.periodic_iff s hc fixed moves
  have aff : Line.Tests f i j c ↔ Affine f := by
    refine ⟨fun u => ?_,fun e => test.mpr (chart_of_affine s e)⟩
    obtain ⟨q,an,nz,_⟩ := u.straighten s hc fixed moves
    refine ⟨q.h,q.m,fun k => q.h (f k 0) - q.m k * q.h 0,an,nz,?_⟩
    intro k x hx
    linarith [q.affine k x hx]
  exact ⟨test.symm,aff,aff.symm.trans
    (test.trans (Line.Period.coincidence_iff s hc fixed moves).symm)⟩

#print axioms periodic_equivalences

end IntervalCheck
