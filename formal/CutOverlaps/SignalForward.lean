import CutOverlaps.SignalGridLimit

/-! On each typical row the starting point varies by at most
a bounded number of grid cells below the Lyapunov speed. The
report can concern any spelled product, including overlaps. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Signal

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K] [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem image_error {P : Cells (Path A)} {n : ℕ} {δ : ℝ} {x y : Path A}
    (acc : Accurate r.inner n P δ) (hit : y ∈ P.atPoint x) :
    dist (s.point y : 𝕜) (composeMaps g n x (s.point (shift n y))) ≤ δ := by
  have close := (Action.at_le _ _ (s.point (shift n y))).trans (acc y x hit)
  rwa [s.word n y,Subtype.dist_eq,r.value] at close

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K] [Nonempty A] [CompactSpace I]
  [Fintype A] [MeasurableSingletonClass A] in
theorem image_exact (n : ℕ) (x : Path A) :
    composeMaps g n x (s.point (shift n x)) = (s.point x : 𝕜) := by
  have eq := congrArg Subtype.val (s.word n x)
  rwa [r.value] at eq

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K] [MeasurableSingletonClass A] in
include d live sub in
theorem propagated {P : Cells (Path A)} {n j L : ℕ} {δ : ℝ} {x y : Path A}
    (acc : Accurate r.inner n P δ) (hit : y ∈ P.atPoint x) (fine : δ ≤ period L/2)
    (small : ((L+j:ℕ):ℝ) + bits (1/(2*d.maximum)) ≤ Drift.total (shift 1) s.speed n x)
    (width : Metric.diam Z * period j ≤ 1) :
    dist (s.point x) (s.point y) ≤ period L := by
  have code := Distortion.in_core s d.compact live sub d.forward
  have hx := code (shift n x)
  have hy := code (shift n y)
  have pos := pos_of_mul_pos_right (zero_lt_one.trans_le (d.derivative_lower n x hx))
    (pow_nonneg (zero_le_one.trans d.big) n)
  rw [s.exact_sum d live sub] at small
  have deriv := derivative_test (zero_lt_one.trans_le d.large) pos small
  have sep := Metric.dist_le_diam_of_mem d.compact.isBounded hy hx
  have close := (d.bilipschitz n x hx hy).1.trans (mul_le_mul deriv sep dist_nonneg
    (half_pos (period_pos _)).le)
  rw [s.image_exact,period_add] at close
  rw [dist_comm,Subtype.dist_eq]
  refine (dist_triangle _ _ _).trans ((add_le_add ((s.image_error acc hit).trans fine)
    close).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left width (period_pos L).le]

include d live sub in
theorem forward_price {a b : ℝ} (nn : 0 ≤ a) (below : a < s.lyapunov p)
    (above : s.lyapunov p < b) {R : ℕ → Cells (Path A)}
    (precise : ∀ᶠ n : ℕ in atTop, Accurate r.inner n (R n) (tolerance (b*n))) :
    Tendsto (fun n => entropy p.law univ (s.coding.cell 0 (linearLevel a n)) (R n) / n)
      atTop (𝓝 0) := by
  suffices ∀ η : ℝ, 0 < η → ∃ B : Set (Path A), MeasurableSet B ∧
      p.law.real Bᶜ ≤ η ∧ ∀ᶠ n : ℕ in atTop, s.coding.shortOn B (R n) 0 (linearLevel a n) by
    simpa only [Coding.moved_zero] using s.coding.sublinear p (i := fun _ => 0) nn this
  intro η pos
  obtain ⟨c,ac,ct⟩ := exists_between below
  obtain ⟨B,mB,price,k,all⟩ := Drift.uniform_lower (p.ergodic (b := 1) one_ne_zero)
    s.measurable_speed (s.integrable_speed d live sub p)
    (fun x => (s.speed_range d live sub x).2) ct pos
  obtain ⟨j,width⟩ := (TestGeometry.mesh_eventually (a := Metric.diam Z) zero_lt_one).exists
  refine ⟨B,mB,price,?_⟩
  filter_upwards [precise,line (below.trans above) 2,
    line ac (1+j+bits (1/(2*d.maximum))+k)] with n acc gap room
  have fine : tolerance (b*n) ≤ period (linearLevel a n)/2 := by
    have enough : (linearLevel a n:ℝ)+1 ≤ b*n := by linarith only [Signal.upper nn n,gap]
    refine (tolerance_anti enough).trans_eq ?_
    rw [Grid.tolerance_add,show tolerance 1 = 1/2 by simpa using tolerance_nat 1,period]
    ring
  intro x hx y hit i
  rw [Coding.shift_zero,Coding.shift_zero]
  refine (s.upper x y i).trans (s.propagated d live sub acc hit fine ?_ width)
  rw [Nat.cast_add]
  linarith only [Signal.upper nn n,room,all x hx n]

end CutOverlaps.Phase.Presentation
