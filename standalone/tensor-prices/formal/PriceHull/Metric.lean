module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-!
# Metric hypotheses and the Euclidean comparison identity

We use the squared-distance formulation of CAT(0). No completeness or
compactness of the target is required for the comparison argument.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull

open RealInnerProductSpace Set

/-- Constant-speed segments satisfying the CN inequality. -/
structure CN (X : Type*) [MetricSpace X] where
  join : X → X → ℝ → X
  zero : ∀ a b, join a b 0 = a
  one : ∀ a b, join a b 1 = b
  speed : ∀ a b s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
    dist (join a b s) (join a b t) = |s - t| * dist a b
  upper : ∀ a b c t, t ∈ Icc (0 : ℝ) 1 →
    dist (join a b t) c ^ 2 ≤
      (1 - t) * dist a c ^ 2 + t * dist b c ^ 2 - t * (1 - t) * dist a b ^ 2

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem CN.start (C : CN X) (a b : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (C.join a b t) a = t * dist a b := by
  simpa only [C.zero, sub_zero, abs_of_nonneg ht.1] using
    C.speed a b t 0 ht (left_mem_Icc.mpr zero_le_one)

theorem CN.finish (C : CN X) (a b : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (C.join a b t) b = (1-t) * dist a b := by
  simpa only [C.one, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using
    C.speed a b t 1 ht (right_mem_Icc.mpr zero_le_one)

def bary (a b : E) (s : ℝ) := (1-s) • a + s • b

theorem bary_sq (a b c : E) (s : ℝ) :
    dist (bary a b s) c ^ 2 =
      (1-s) * dist a c ^ 2 + s * dist b c ^ 2 - s * (1-s) * dist a b ^ 2 := by
  have eq : bary a b s - c = (1-s) • (a-c) + s • (b-c) := by unfold bary; module
  rw [dist_eq_norm, eq, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show a - b = (a - c) - (b - c) by abel, norm_sub_sq_real (a - c) (b - c)]
  ring

theorem bary_start (a b : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (bary a b s) a = s * dist a b := by
  rw [dist_eq_norm, show bary a b s - a = s • (b - a) by unfold bary; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, dist_comm, dist_eq_norm]

theorem bary_finish (a b : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (bary a b s) b = (1-s) * dist a b := by
  rw [dist_eq_norm, show bary a b s - b = (1-s) • (a - b) by unfold bary; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2), dist_eq_norm]

/-- A flat segment with the correct endpoint distances is a CN segment.
In particular one does not have to postulate that an isometry on a convex
region intertwines its segments. -/
theorem CN.unique (C : CN X) (a b c : X) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h₁ : dist c a = s * dist a b) (h₂ : dist c b = (1-s) * dist a b) :
    C.join a b s = c := by
  have h := C.upper a b c s hs
  rw [dist_comm a c, dist_comm b c, h₁, h₂] at h
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := C.join a b s) (y := c)]

theorem CN.flat (C : CN X) {f : E → X} (hf : Isometry f)
    (a b : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    C.join (f a) (f b) s = f (bary a b s) :=
  C.unique _ _ _ hs (by rw [hf.dist_eq, hf.dist_eq, bary_start _ _ hs])
    (by rw [hf.dist_eq, hf.dist_eq, bary_finish _ _ hs])

end PhasePrices.Hull
