import CutOverlaps.SignalForward

/-! Terminal recovery from a nearby product and a high resolution
reading of its image. The inverse bound uses the derivative at
the actual tail point, never a worst-case rate over spellings. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Signal

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K] [MeasurableSingletonClass A] in
include d live sub in
theorem near_tail {P : Cells (Path A)} {n u j : ℕ} {t b : ℝ} {x y : Path A}
    (acc : Accurate r.inner n P (tolerance b)) (hit : y ∈ P.atPoint x)
    (image : dist (s.point x) (s.point y) ≤ tolerance b)
    (high : Drift.total (shift 1) s.speed n x ≤ t)
    (room : t+u+j ≤ b) (sep : 2*d.maximum*period j ≤ 1) :
    dist (s.point (shift n x)) (s.point (shift n y)) ≤ period u := by
  have code := Distortion.in_core s d.compact live sub d.forward
  have hx := code (shift n x)
  have hy := code (shift n y)
  let D := ‖deriv (composeMaps g n x) (s.point (shift n x))‖
  have pos : 0 < D := pos_of_mul_pos_right
    (zero_lt_one.trans_le (d.derivative_lower n x hx))
    (pow_nonneg (zero_le_one.trans d.big) n)
  rw [s.exact_sum d live sub] at high
  have scale : tolerance b ≤ D*period u*period j := by
    refine (tolerance_anti room).trans ?_
    rw [Grid.tolerance_add,Grid.tolerance_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (derivative_reverse pos high) (period_pos _).le) (period_pos _).le
  have err := s.image_error acc hit
  rw [Subtype.dist_eq] at image
  rw [dist_comm] at err image
  have raw := (dist_triangle _ _ _).trans (add_le_add err image)
  have inv := (d.bilipschitz n x hx hy).2
  rw [s.image_exact] at inv
  rw [dist_comm,Subtype.dist_eq]
  apply le_of_mul_le_mul_left _ pos
  refine inv.trans ((mul_le_mul_of_nonneg_left (raw.trans (add_le_add scale scale))
    (zero_le_one.trans d.large)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left sep (mul_pos pos (period_pos u)).le]

def fineRead (Z : Cells (Path A)) (b : ℝ) : Prop :=
  ∀ x y, y ∈ Z.atPoint x → dist (s.point x) (s.point y) ≤ tolerance b

include d live sub in
theorem inverse_price {a b : ℝ} (nn : 0 ≤ a) (room : s.lyapunov p + a < b)
    {R Q : ℕ → Cells (Path A)}
    (precise : ∀ᶠ n : ℕ in atTop, Accurate r.inner n (R n) (tolerance (b*n)))
    (fine : ∀ᶠ n : ℕ in atTop, s.fineRead (Q n) (b*n)) :
    Tendsto (fun n => entropy p.law univ (Grid.moved (s.coding.cell 0 (linearLevel a n)) n)
      ((R n).pair (Q n)) / n) atTop (𝓝 0) := by
  apply s.coding.sublinear p nn
  intro η pos
  obtain ⟨c,above,small⟩ := exists_between (lt_sub_iff_add_lt.mpr room)
  have nonneg (x : Path A) : 0 ≤ s.speed x :=
    (bits_nonneg d.small.1.le d.small.2.le).trans (s.speed_range d live sub x).1
  obtain ⟨B,mB,price,k,all⟩ := Drift.uniform_upper (p.ergodic (b := 1) one_ne_zero)
    s.measurable_speed (s.integrable_speed d live sub p) nonneg above pos
  obtain ⟨j,sep⟩ := (TestGeometry.mesh_eventually (a := 2*d.maximum) zero_lt_one).exists
  refine ⟨B,mB,price,?_⟩
  filter_upwards [precise,fine,line (lt_sub_iff_add_lt.mp small) (k+1+j)] with n acc seen gap
  intro x hx y hit i
  refine (s.upper _ _ i).trans (s.near_tail d live sub acc hit.1
    (seen x y hit.2) (all x hx n) ?_ sep)
  linarith only [Signal.upper nn n,gap]

end CutOverlaps.Phase.Presentation
