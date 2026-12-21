import CutOverlaps.RadialLimits

noncomputable section

/-! A word observation atom fits inside a fixed
multiple of its mesh. In the other direction a ball
of one mesh is contained in the tube of the atom. -/

open MeasureTheory MobiusOverlaps.Cuts Set
namespace CutOverlaps.Dictionary.Natural
open Transfer Phase

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

theorem near {n : ℕ} {x y : Path A} (same : reading s c n y = reading s c n x) :
    code r norm y ∈ Metric.ball (code r norm x) (radius s (extent K + 3) x n) := by
  have eq : L s n y = L s n x := (Prod.mk.inj same).1
  have gridSame : (grid K).cell (L s n y) (B s c n y) =
      (grid K).cell (L s n x) (B s c n x) := (Prod.mk.inj same).2
  rw [eq] at gridSame
  have e : (2:ℝ)^L s n x * dist (B s c n y) (B s c n x) ≤ extent K :=
    (grid K).small _ _ _ gridSame
  have d := mul_le_mul_of_nonneg_left e (period_pos (L s n x)).le
  rw [←mul_assoc,mul_comm (period _),TestGeometry.cancel_period,one_mul] at d
  have hi := error r norm y n
  rw [eq] at hi
  rw [Metric.mem_ball,radius]
  have tail := error r norm x n
  rw [dist_comm] at tail
  linarith only [period_pos (L s n x),d,hi,tail,dist_triangle (code r norm y) (B s c n y)
    (code r norm x),dist_triangle (B s c n y) (B s c n x) (code r norm x)]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A)

def surprise (p : Process A) (s : A → RatioMark K) (c : A → Space K) (n : ℕ) (x : Path A) :=
  bits (p.law.real ((word s c n).atPoint x))

theorem live (hp : p.Positive) (n : ℕ) (x : Path A) :
    0 < p.law.real ((word s c n).atPoint x) := by
  refine (p.cylinder_pos hp (block 0 n x)).trans_le (measureReal_mono ?_)
  exact fun y hy => (word_at s c n x y).mpr (depends _ _ _ hy)

theorem outer (hp : p.Positive) (n : ℕ) (x : Path A) :
    bits (ballMass r norm p (extent K+3) x n) ≤ surprise p s c n x := by
  apply Cells.bit_order (live (s := s) (c := c) p hp n x)
  rw [ballMass,image,measureReal_def,measureReal_def,Measure.map_apply (measurable r norm)
    Metric.isOpen_ball.measurableSet]
  exact measureReal_mono fun y hy => near r norm ((word_at s c n x y).mp hy)

theorem inner (hp : p.Positive) (n : ℕ) (x : Path A) :
    bits (p.law.real (tube r norm n ((word s c n).atPoint x))) ≤ bits (ballMass r norm p 1 x n) := by
  apply Cells.bit_order (mass r norm hp x (a := radius s 1 x n)
    (mul_pos zero_lt_one (period_pos _)))
  rw [image,measureReal_def,Measure.map_apply (measurable r norm) Metric.isOpen_ball.measurableSet,
    radius,one_mul]
  exact measureReal_mono fun _ hy => mem_iUnion₂.mpr ⟨x,(word s c n).mem x,hy⟩

end CutOverlaps.Dictionary.Natural

/-! The natural word observations have the expected
pointwise entropy slope. The word scale and the
point are both sampled from the original path. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Dictionary.Natural
open Transfer

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} {s : A → RatioMark K} {c : A → Space K}
    {r : ClockRange s} {norm : Layout.normalized s c} {D : ℝ}

theorem point_limit (hp : p.Positive) (exactDim : Ball.Exact (image r norm p) D) :
    ∀ᵐ x ∂p.law, Tendsto (fun n : ℕ => surprise p s c n x / n)
      atTop (𝓝 (D*chi p s)) := by
  apply Information.almost_limit
  · intro t lt
    have pos : 0 < extent K + 3 := add_pos_of_nonneg_of_pos (extent_nn _) (by norm_num)
    filter_upwards [radial_price exactDim pos] with x hx
    filter_upwards [hx.eventually_const_lt lt,eventually_gt_atTop 0] with n h pn
    rw [mul_comm]
    exact ((lt_div_iff₀ (by exact_mod_cast pn : 0 < (n:ℝ))).mp h).le.trans
      (outer r norm p hp n x)
  intro t gt
  obtain ⟨u,low,high⟩ := exists_between gt
  filter_upwards [radial_price exactDim zero_lt_one,
    tube_price r norm p (sub_pos.mpr high)] with x hx ht
  filter_upwards [hx.eventually_lt_const low,eventually_gt_atTop 0,ht] with n h pn paid
  have a := (div_lt_iff₀ (by exact_mod_cast pn : 0 < (n:ℝ))).mp h
  unfold surprise
  linarith only [a,paid,inner r norm p hp n x]

end CutOverlaps.Dictionary.Natural
