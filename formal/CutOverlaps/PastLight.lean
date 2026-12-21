import CutOverlaps.PastInvariant

/-! Discount a word if its length reaches the comparison depth
and a representative point has small projected ball mass.
A tube of compatible words can then carry little discounted mass. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
open Phase
variable (u : Space K) {a d : ℕ} {β : ℝ}

def sight (x : Path A) := project u (Natural.code r norm x)
def diameter (K : Type*) [Fintype K] := 4*extent K + 13

theorem visible : Measurable (sight r norm u) :=
  (show Continuous (project u) by unfold project; fun_prop).measurable.comp
    (Natural.measurable r norm)

def light (d : ℕ) (β : ℝ) (w : Word A a) :=
  d ≤ Natural.L s a (extend w) ∧ ∃ x : Path A, block 0 a x = w ∧
    (p.law.map (sight r norm u)).real
      (Metric.ball (sight r norm u x) (diameter K * period d)) ≤ tolerance (β*d)

def window (v z : Space K) (d : ℕ) (β : ℝ) (y : Path A) (a : ℕ) :=
  compatible s c d v z (block 0 a y) ∧ light p r norm u d β (block 0 a y)

theorem light_total (hu : ‖u‖ = 1) {v : Space K} (hv : ‖v‖ = 1)
    (inv : invariantLine s u) (close : dist u v ≤ period d)
    (j : ℕ) (x : Path A) (z : Space K) (a : ℕ) :
    p.law.real {y | window p r norm u ((multiply s j x).unitaryPart.symm v) z d β y a}
      ≤ tolerance (β*d) := by
  let O := (multiply s j x).unitaryPart.symm
  let S := {y | window p r norm u (O v) z d β y a}
  have near (y : Path A) (hy : y ∈ S) :
      (2:ℝ)^d * dist (sight r norm u y) z ≤ 2*extent K+6 := by
    have le := hy.2.1
    unfold Natural.L at le
    rw [multiply_depends s _ (read_extend (block 0 a y))] at le
    exact near_admitted r norm hu hv inv close j x z y le hy.1
  rcases S.eq_empty_or_nonempty with empty|live
  · change p.law.real S ≤ _
    rw [empty,measureReal_empty]
    exact (tolerance_pos _).le
  obtain ⟨y,hy⟩ := live
  obtain ⟨w,hw,cost⟩ := hy.2.2
  have win : w ∈ S := by
    change window p r norm u (O v) z d β w a
    rw [window,hw]
    exact hy
  rw [measureReal_def,Measure.map_apply (visible r norm u) Metric.isOpen_ball.measurableSet] at cost
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans cost
  intro t ht
  change sight r norm u t ∈ Metric.ball (sight r norm u w) (diameter K * period d)
  rw [Metric.mem_ball]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^d by positivity)
  have e := dist_triangle (sight r norm u t) z (sight r norm u w)
  rw [dist_comm z] at e
  rw [mul_left_comm,TestGeometry.cancel_period,mul_one,diameter]
  linarith only [near t ht,near w win,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (2:ℝ)^d)]

end CutOverlaps.Dictionary.Past
