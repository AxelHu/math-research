import ConditionalPowers.GPMultiplicity

/-! Word-level identities. The normalized prefix coordinates remove
the constant address offset in an arbitrary concatenation. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.Branches

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

variable {k n : ℕ}

theorem on_zero (w : Word k) : tiny.wordMap k w zeroPoint = tiny.code (fill w) := by
  have pre : fill w ∈ symbolic w := by
    intro j
    simp [fill,j.isLt]
  have eq : GPProjectedCylinders.drop k (fill w) = fun _ => 0 := by
    funext j
    rw [GPProjectedCylinders.drop,fill,dif_neg (by omega)]
  rw [word w (fill w) pre,eq]
  rfl

theorem coordinates (w : Word k) (z : ℂ) :
    tiny.wordMap k w z = point w + zeroPoint + tiny.b⁻¹^k * (z-zeroPoint) := by
  rw [point,← on_zero,affine w zeroPoint,affine w z]
  ring

theorem concatenate (w : Word k) (a : Word n) (z : ℂ) :
    tiny.wordMap (k+n) (Fin.append w a) z =
      tiny.wordMap k w (tiny.wordMap n a z) := by
  rw [coordinates,GPWords.append,pow_add,coordinates w,coordinates a]
  ring

def inverse (v : Circle) (w : Word k) (y : ℝ) :=
  scale k * (y - project v (tiny.wordMap k w 0))

theorem continuous_inverse (v : Circle) (w : Word k) : Continuous (inverse v w) :=
  continuous_const.mul (continuous_id.sub continuous_const)

theorem left (v : Circle) (w : Word k) (z : ℝ) :
    inverse v w (branch v w z) = z := by
  rw [inverse,branch,add_sub_cancel_left,radius,mul_inv_cancel_left₀ (scale_pos k).ne']

theorem inverse_law (v : Circle) (w : Word k) :
    volume.map (inverse v w) = ENNReal.ofReal (radius k) • (volume : Measure ℝ) := by
  ext A ma
  rw [Measure.map_apply (continuous_inverse v w).measurable ma,
    Measure.smul_apply,smul_eq_mul]
  have eq := GPProjectedCylinders.length v w (inverse v w ⁻¹' A)
  have pre : branch v w ⁻¹' (inverse v w ⁻¹' A) = A := by
    ext z
    simp only [mem_preimage,left]
  rw [pre] at eq
  rw [eq,← mul_assoc,← ENNReal.ofReal_mul (rad_pos k).le,radius,
    inv_mul_cancel₀ (scale_pos k).ne',ENNReal.ofReal_one,one_mul]

theorem normalize (n : ℕ) :
    weight n * ENNReal.ofReal (radius n) = (169 : ℝ≥0∞)⁻¹^n := by
  rw [probability_factor,mul_right_comm,← ENNReal.ofReal_mul (scale_pos n).le,radius,
    mul_inv_cancel₀ (scale_pos n).ne',ENNReal.ofReal_one,one_mul]

theorem factor (k n : ℕ) : weight (k+n) = weight k * weight n := by
  rw [weight,weight,weight,pow_add,ENNReal.ofReal_mul (by positivity)]

theorem hit_split {v : Circle} {y : ℝ} {U : Set ℂ} {w : Word k} {a : Word n}
    (h : Fin.append w a ∈ hit v y U (k+n)) :
    w ∈ hit v y U k ∧ inverse v w y ∈ Y (v * spin k) a := by
  obtain ⟨_,⟨⟨hx,hy⟩,hu⟩,z,hz,rfl⟩ := mem_hit.mp h
  rw [concatenate] at hx hy hu
  have tail : tiny.wordMap n a z ∈ cell a := ⟨z,hz,rfl⟩
  have inc := GPBranchCount.inside a tail
  refine ⟨mem_hit.mpr ⟨_,⟨⟨hx,hy⟩,hu⟩,_,inc,rfl⟩,_,tail,?_⟩
  change project v (tiny.wordMap k w (tiny.wordMap n a z)) = y at hy
  rw [← hy,project_affine v w,left]

end SliceOscillations.Branches
