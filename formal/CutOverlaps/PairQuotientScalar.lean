import CutOverlaps.PairQuotientFrame
import CutOverlaps.LineSimilarity

/-! For a unit direction in the surviving line, normalize its
coordinate to [0,1]. The original and induced actions then have
one and the same scalar factor, with its sign retained. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.History.Sim.Frame
open Components Dictionary Dictionary.Transfer Dictionary.Past
open Dictionary.Past.Quotient Dictionary.Past.Dynamic Dictionary.Packet Module

variable {A : Type*} (q : Frame A) (real : q.real) {V : Plane (Fin 2)}

variable (u : Axis (Fin 2))

def scalar (x : Space (Fin 2)) := (⟪u.val,x⟫ + 1)/2

def liftScalar (t : ℝ) := (2*t - 1) • u.val

theorem scalar_lift (t : ℝ) : scalar u (liftScalar u t) = t := by
  rw [scalar,liftScalar,real_inner_smul_right,real_inner_self_eq_norm_sq,u.property]
  ring

theorem lift_scalar (x : Space (Fin 2)) : liftScalar u (scalar u x) = ⟪u.val,x⟫ • u.val := by
  rw [scalar,liftScalar]
  congr 1
  ring

theorem lift_dist (s t : ℝ) : dist (liftScalar u s) (liftScalar u t) = 2 * dist s t := by
  rw [dist_eq_norm,liftScalar,liftScalar,←sub_smul,norm_smul,Real.norm_eq_abs,u.property,
    mul_one,Real.dist_eq,show (2*s-1)-(2*t-1) = 2*(s-t) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

def offset (i : A) := (⟪u.val,q.translation i⟫ + 1 - q.factor i)/2

def line (i : A) (x : ℝ) := q.factor i * x + q.offset u i

theorem scalar_affine (i : A) (x : Space (Fin 2)) :
    scalar u (q.factor i • x + q.translation i) = q.line u i (scalar u x) := by
  rw [scalar,inner_add_right,real_inner_smul_right,line,scalar,offset]
  ring

theorem quotient_step (view : ∀ x, perpendicular V x = ⟪u.val,x⟫ • u.val)
    (i : A) (x : Space (Fin 2)) :
    q.quotient V i x = liftScalar u (q.line u i (scalar u x)) := by
  rw [←q.scalar_affine,lift_scalar]
  exact view _

include real in
theorem line_maps (i : A) : MapsTo (q.line u i) Line.segment Line.segment := by
  intro x hx
  have one : |2*x-1| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have bound : |⟪u.val,q.translation i⟫| ≤ ‖q.translation i‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) u.val (q.translation i)
    rwa [u.property,one_mul,Real.norm_eq_abs] at h
  have le : |q.factor i * (2*x-1) + ⟪u.val,q.translation i⟫| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,q.norm_factor real,add_comm]
    exact (add_le_add bound (mul_le_of_le_one_right (q.positive i).le one)).trans (q.bounded i)
  have both := abs_le.mp le
  change 0 ≤ q.line u i x ∧ q.line u i x ≤ 1
  unfold line offset
  constructor <;> linarith only [both.1,both.2]

include real in
theorem line_size (i : A) : 0 < |q.factor i| ∧ |q.factor i| < 1 := by
  rw [q.norm_factor real]
  exact q.size i

theorem line_derivative (i : A) (x : ℝ) : deriv (q.line u i) x = q.factor i :=
  (((hasDerivAt_id' x).const_mul (q.factor i)).add_const (q.offset u i)).deriv.trans (mul_one _)

include real in
theorem line_interval : Line.Interval (q.line u) := by
  refine ⟨q.line_maps real u,fun i _ _ =>
    (analyticAt_const.mul analyticAt_id).add analyticAt_const,?_⟩
  intro i x _
  rw [q.line_derivative]
  exact q.line_size real i

end CutOverlaps.History.Sim.Frame