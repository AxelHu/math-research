import CutOverlaps.PlaneSystem

/-! Coordinates used in the tests are genuine evaluations
of products at a common input, with distance multiplied by
the same normalization across the cell. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open scoped NNReal
namespace CutOverlaps.Geometric
open Components Phase

structure Scaled (X : Type*) (r : ℝ≥0) where
  val : X

variable {X : Type*} [MetricSpace X] {r : ℝ≥0}

instance scaledMetric : PseudoMetricSpace (Scaled X r) where
  dist x y := (r:ℝ) * dist x.val y.val
  dist_self x := by rw [dist_self,mul_zero]
  dist_comm x y := by rw [dist_comm x.val]
  dist_triangle x y z := by
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) r.2

variable {A : Type*} [Nonempty A] {f : A → Action X}
    {b j : ℕ} {x : X} {u v : Path A} {t d : ℝ}

def coordinates (f : A → Action X) (b : ℕ) (x : X) (r : ℝ≥0) (w : Word A b) : Scaled X r :=
  ⟨(point f b w).map x⟩

def gap (f : A → Action X) (b : ℕ) (x : X) (r : ℝ≥0) (u v : Path A) :=
  (r:ℝ) * dist ((multiply f b u).map x) ((multiply f b v).map x)

theorem distance (u v : Path A) :
    dist (coordinates f b x r (block 0 b u)) (coordinates f b x r (block 0 b v)) =
      gap f b x r u v := by
  change (r:ℝ) * dist ((point f b (block 0 b u)).map x) ((point f b (block 0 b v)).map x) = _
  rw [point_eq,point_eq]
  rfl

variable [CompactSpace X]

omit [Nonempty A] in
theorem gap_upper (factor : (r:ℝ) ≤ 2^j) :
    gap f b x r u v ≤ (2:ℝ)^j * dist (multiply f b u) (multiply f b v) :=
  mul_le_mul factor (Action.at_le _ _ _) dist_nonneg (by positivity)

omit [Nonempty A] in
theorem gap_small (factor : (r:ℝ) ≤ 2^j)
    (near : dist (multiply f b u) (multiply f b v) ≤ period (2*j)) :
    gap f b x r u v ≤ period j := by
  refine (gap_upper factor).trans ((mul_le_mul_of_nonneg_left near (by positivity)).trans ?_)
  rw [period,tolerance_cost,period,Nat.cast_mul,Nat.cast_ofNat]
  exact tolerance_anti (by linarith)

omit [Nonempty A] in
theorem gap_large (factor : (r:ℝ) ≤ 2^j) (cover : d + (j:ℝ) ≤ t)
    (low : tolerance d ≤ gap f b x r u v) :
    tolerance t ≤ dist (multiply f b u) (multiply f b v) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^j by positivity)
  rw [tolerance_cost]
  exact (tolerance_anti (by linarith only [cover] : d ≤ t-j)).trans
    (low.trans (gap_upper factor))

end CutOverlaps.Geometric
