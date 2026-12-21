import CriticalNullity.Assembly

/-! For full rank, one can centre a patch separately at each point.
The resulting estimates are uniform on the parameter set. -/

open MeasureTheory Filter Finset Metric
noncomputable section

namespace CriticalNullity

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {w d : ℕ → ℝ}
  {k : ℕ → C(Y × Y, ℝ)} {M B C : ℝ}

structure Anchors (μ : Measure X) (d w : ℕ → ℝ) (k : ℕ → C(Y × Y, ℝ))
    (M : ℝ) (o : Y) where
  patch : ∀ n, X → Patch μ d w k n
  core : ∀ n x, x ∈ (patch n x).core
  centre : ∀ n x, (patch n x).loc x = o
  bound : ∀ n x, (patch n x).profile.1 ≤ M

namespace Anchors

variable {o : Y} (A : Anchors μ d w k M o)

def models (n : ℕ) : Set (Profile Y) := Set.range fun x => (A.patch n x).profile

variable [BorelSpace Y] [CompactSpace Y]

/-- A pointwise potential bound at the origin of each positive-mass
limit suffices. The eventual threshold does not depend on x. -/
theorem uniform (hw : ∀ i, 0 ≤ w i) (h0 : 0 ≤ B) (hBC : B < C)
    (hlim : ∀ z, Arrives A.models z → 0 < z.1 →
      ∀ L, potential (partialKernel k L) z o ≤ B) :
    ∀ L, ∀ᶠ n in atTop, ∀ x, charges μ d w n L x ≤ C := by
  have hm : ∀ n, ∀ z ∈ A.models n, z.1 ∈ Set.Icc 0 M := by
    rintro n _ ⟨x, rfl⟩
    refine ⟨?_, A.bound n x⟩
    rw [(A.patch n x).scale]
    exact mul_nonneg measureReal_nonneg (hw n)
  intro L
  filter_upwards [transfer_at_anchor _ o hm hlim h0 hBC L] with n hn x
  apply ((A.patch n x).local_bound (hw n) x (A.core n x) L).trans
  rw [A.centre]
  exact hn _ ⟨x, rfl⟩

/-- Density comparison at one point transfers the estimate to a second
measure. The lower comparison can start at a point-dependent level. -/
theorem comparison (hw : ∀ i, 0 ≤ w i) (h0 : 0 ≤ B) (hBC : B < C)
    (hlim : ∀ z, Arrives A.models z → 0 < z.1 →
      ∀ L, potential (partialKernel k L) z o ≤ B)
    {ξ : Measure X} {x : X} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ᶠ n in atTop, ξ.real (closedBall x (d n)) ≤ b * μ.real (closedBall x (d n))) :
    LateBound (fun i => w i * ξ.real (closedBall x (d i))) (b * C) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  intro L
  filter_upwards [eventually_ge_atTop N, A.uniform hw h0 hBC hlim L] with n hn hu
  apply le_trans _ (mul_le_mul_of_nonneg_left (hu x) hb)
  unfold charges window
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hN _ (hn.trans (Nat.le_add_right n i))) (hw _)

end Anchors

end CriticalNullity
