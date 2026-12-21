import KleinCorrelations.Equatorial
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The tensor-product equatorial operators in the bitstring basis

Each local matrix exchanges the two values of its own bit with
conjugate phases. We verify complex linearity, the reflection laws,
cross-site commutation and the product action before evaluating the
state. The real operators are restrictions of the complex ones.
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace KleinCorrelations.GHZ

variable {J : Type*} [DecidableEq J]

abbrev Space (J : Type*) := EuclideanSpace ℂ (J → Bool)

def flip (j : J) (x : J → Bool) : J → Bool :=
  fun i => if i = j then !x i else x i

@[simp] lemma flip_same (j : J) (x : J → Bool) : flip j x j = !x j := by simp [flip]

@[simp] lemma flip_other {i j : J} (h : i ≠ j) (x : J → Bool) : flip j x i = x i := by
  simp [flip, h]

@[simp] lemma flip_twice (j : J) (x : J → Bool) : flip j (flip j x) = x := by
  funext i
  by_cases h : i = j
  · subst i; simp
  · simp [h]

lemma flip_comm {i j : J} (x : J → Bool) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

def dir (v : Bool) (t : ℝ) : ℝ := if v then t else -t

def wave (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp [wave, add_mul, Complex.exp_add]

@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]

@[simp] lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def complexOp (j : J) (t : ℝ) : Module.End ℂ (Space J) where
  toFun v := WithLp.toLp 2 fun x => wave (dir (x j) t) * v (flip j x)
  map_add' u v := by
    apply PiLp.ext
    intro x
    change wave (dir (x j) t) * (u (flip j x) + v (flip j x)) = _
    exact mul_add _ _ _
  map_smul' c v := by
    apply PiLp.ext
    intro x
    change wave (dir (x j) t) * (c * v (flip j x)) = c * (wave (dir (x j) t) * v (flip j x))
    exact mul_left_comm _ _ _

def op (j : J) (t : ℝ) : Module.End ℝ (Space J) where
  toFun := complexOp j t
  map_add' := map_add _
  map_smul' c v := by
    apply PiLp.ext
    intro x
    change wave (dir (x j) t) * (c • v (flip j x)) = c • (wave (dir (x j) t) * v (flip j x))
    simp only [Complex.real_smul]
    exact mul_left_comm _ _ _

lemma op_apply (j : J) (t : ℝ) (v : Space J) (x : J → Bool) :
    op j t v x = wave (dir (x j) t) * v (flip j x) := rfl

lemma op_sq (j : J) (t : ℝ) : op j t * op j t = 1 := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  rw [Module.End.mul_apply, op_apply, op_apply, flip_twice, flip_same, ← mul_assoc, ← wave_add]
  have hz : dir (x j) t + dir (!x j) t = 0 := by cases x j <;> simp [dir]
  rw [hz, wave_zero, one_mul]
  rfl

lemma op_cross (i j : J) (h : i ≠ j) (s t : ℝ) : Commute (op i s) (op j t) := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp only [Module.End.mul_apply, op_apply, flip_other h, flip_other h.symm]
  rw [flip_comm (i := j) (j := i), mul_left_comm]

variable [Fintype J]

lemma op_norm (j : J) (t : ℝ) (v : Space J) : ‖op j t v‖ = ‖v‖ := by
  let e : (J → Bool) ≃ (J → Bool) := ⟨flip j, flip j, flip_twice j, flip_twice j⟩
  have hh : ‖op j t v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [op_apply, norm_mul, wave_norm, one_mul]
    exact e.sum_comp (fun x => ‖v x‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

lemma op_symmetric (j : J) (t : ℝ) : (op j t).IsSymmetric := by
  have hp : Preserves (op j t) :=
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (op j t)).mp (op_norm j t)
  intro u v
  have he := hp u (op j t v)
  rwa [← Module.End.mul_apply, op_sq, Module.End.one_apply] at he

lemma complex_symmetric (j : J) (t : ℝ) : (complexOp j t).IsSymmetric := by
  have hp := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (complexOp j t)).mp (op_norm j t)
  intro u v
  have he := hp u (complexOp j t v)
  have hv : complexOp j t (complexOp j t v) = v :=
    LinearMap.congr_fun (op_sq j t) v
  rwa [hv] at he

end KleinCorrelations.GHZ
