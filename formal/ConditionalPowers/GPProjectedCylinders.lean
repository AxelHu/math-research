import ConditionalPowers.GPMassEstimate
import ConditionalPowers.IndependentSuffix

/-! Pulling a scalar null set through any fixed symbolic cylinder.
At overlap points every choice of address works. -/

noncomputable section
namespace ConditionalPowers.GPProjectedCylinders

open Set Function Metric MeasureTheory ProbabilityTheory GaussianPins
open scoped ENNReal
open GPWords GPMassEstimate OriginalSharpGP

variable {n : ℕ}

def drop (n : ℕ) (x : Stream) : Stream := fun j => x (n+j)

theorem drop_meas (n : ℕ) : Measurable (drop n) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (n+j))

theorem word (w : Word n) (x : Stream) (hx : x ∈ symbolic w) :
    tiny.code x = tiny.wordMap n w (tiny.code (drop n x)) := by
  induction n generalizing x with
  | zero =>
    have eq : drop 0 x = x := by funext j; simp [drop]
    rw [eq,System.wordMap]
  | succ n ih =>
    let y : Stream := fun j => x (j+1)
    have hy : y ∈ symbolic (fun i : Fin n => w i.succ) := fun i => hx i.succ
    have eq : drop n y = drop (n+1) x := by funext j; simp [drop,y,Nat.succ_add]
    rw [tiny.shift x,System.wordMap,show x 0 = w 0 from hx 0,← eq]
    exact congrArg _ (ih _ y hy)

theorem affine (w : Word n) (z : ℂ) :
    tiny.wordMap n w z = tiny.wordMap n w 0 + tiny.b⁻¹^n * z := by
  induction n generalizing z with
  | zero => simp [System.wordMap]
  | succ n ih =>
    rw [System.wordMap,System.wordMap,System.step,System.step,ih _ z,pow_succ']
    ring

def branch (v : Circle) (w : Word n) (z : ℝ) :=
  project v (tiny.wordMap n w 0) + radius n * z

theorem continuous_branch (v : Circle) (w : Word n) : Continuous (branch v w) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem project_affine (v : Circle) (w : Word n) (z : ℂ) :
    project v (tiny.wordMap n w z) = branch v w (project (v * spin n) z) := by
  have eq (z : ℂ) : (v : ℂ) * (tiny.b⁻¹^n * z) =
      ((scale n)⁻¹ : ℝ) * ((↑(v * spin n) : ℂ) * z) := by rw [base,Circle.coe_mul]; ring
  unfold branch project
  rw [affine,mul_add,eq,Complex.add_re,Complex.re_ofReal_mul]
  rfl

theorem project_word (v : Circle) (w : Word n) (x : Stream) (hx : x ∈ symbolic w) :
    obs v x = branch v w (obs (v * spin n) (drop n x)) := by
  unfold obs
  rw [word w x hx,project_affine]

/-- No disjointness of the projected cylinders is used. A global null
event remains null after conditioning on each individual address word. -/
theorem pull_event (v : Circle) (w : Word n) (Z : Set ℝ) (mZ : MeasurableSet Z)
    (zero : productLaw 169 (symbolic w ∩ obs v ⁻¹' Z) = 0) :
    sigma (v * spin n) (branch v w ⁻¹' Z) = 0 := by
  let p := productLaw 169
  let q := ProbabilityTheory.cond p (symbolic w)
  have pos : p (symbolic w) ≠ 0 := by
    unfold p
    rw [mass]
    exact pow_ne_zero _ (by simp)
  have tail : q.map (drop n) = p :=
    IndependentSuffix.iid_drop_conditioned (GaussianPins.symbol 169) n w pos
  have avoids : ∀ᵐ x ∂q, obs v x ∉ Z := by
    have null : q (obs v ⁻¹' Z) = 0 := by
      unfold q p
      rw [ProbabilityTheory.cond_apply (symbolic_meas w),zero,mul_zero]
    exact measure_eq_zero_iff_ae_notMem.mp null
  have inside : ∀ᵐ x ∂q, x ∈ symbolic w := ae_cond_mem (symbolic_meas w)
  let B := obs (v * spin n) ⁻¹' (branch v w ⁻¹' Z)
  have measurable : MeasurableSet B :=
    ((continuous_project (v * spin n)).comp tiny.code_continuous).measurable
      ((continuous_branch v w).measurable mZ)
  rw [sigma,tiny.projected_law,
    Measure.map_apply ((continuous_project _).comp tiny.code_continuous).measurable
      ((continuous_branch v w).measurable mZ)]
  change p B = 0
  rw [← tail,Measure.map_apply (drop_meas n) measurable]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [inside,avoids] with x hx ha
  rw [project_word v w x hx] at ha
  exact ha

theorem pull_null (v : Circle) (w : Word n) (Z : Set ℝ) (mZ : MeasurableSet Z)
    (zero : sigma v Z = 0) : sigma (v * spin n) (branch v w ⁻¹' Z) = 0 := by
  rw [sigma,tiny.projected_law,
    Measure.map_apply ((continuous_project v).comp tiny.code_continuous).measurable mZ] at zero
  exact pull_event v w Z mZ (measure_mono_null inter_subset_right zero)

theorem length (v : Circle) (w : Word n) (A : Set ℝ) :
    volume (branch v w ⁻¹' A) = ENNReal.ofReal (scale n) * volume A := by
  change volume ((radius n * ·) ⁻¹' ((project v (tiny.wordMap n w 0) + ·) ⁻¹' A)) = _
  rw [Real.volume_preimage_mul_left (rad_pos n).ne',measure_preimage_add,
    radius,inv_inv,abs_of_pos (scale_pos n)]

theorem contained (v : Circle) (w : Word n) (x : Stream) (hx : x ∈ symbolic w) :
    branch v w '' N (v * spin n) ⊆ closedBall (obs v x) (25 * radius n) := by
  rintro z ⟨_,⟨_,⟨y,rfl⟩,rfl⟩,rfl⟩
  rw [project_word v w x hx]
  apply mem_closedBall.mpr
  change dist (branch v w (obs (v*spin n) y)) (branch v w (obs (v*spin n) (drop n x))) ≤ _
  have h := tiny.prefix_bound 0 y (drop n x) (by simp)
  rw [pow_zero,inv_one,one_mul,Complex.dist_eq] at h
  have small : |obs (v*spin n) y - obs (v*spin n) (drop n x)| ≤ 25 := by
    unfold obs
    rw [← difference]
    exact (projection_le _ _).trans (h.trans (by norm_num [System.diamBound,tiny]))
  rw [branch,branch,dist_add_left,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (rad_pos n),
    mul_comm 25]
  exact mul_le_mul_of_nonneg_left small (rad_pos n).le

end ConditionalPowers.GPProjectedCylinders
