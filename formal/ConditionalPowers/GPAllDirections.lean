import ConditionalPowers.GPBlockSelection
import ConditionalPowers.GPBlockScales
import ConditionalPowers.GPMassEstimate
import ConditionalPowers.GPLineUpper

/-!
For the fixed 169-map model all projected laws have local dimension
one. Only the finite prefix estimates, density of the actual rotations,
and the scalar measure estimates enter.
-/

noncomputable section
namespace ConditionalPowers.GPAllDirections

open Filter Topology MeasureTheory
open scoped ENNReal
open GPWords GPCollisionBlocks GPBlockSelection GPBlockScales GPMassEstimate
  SharpScalePassage OriginalSharpGP FibreMeasure

/-- A uniform probability estimate. The initial offset Q is independent
of the direction v and the number of blocks L. -/
theorem geometric {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    ∃ Q : ℕ, ∀ (v : Circle) (L : ℕ),
      (sigma v).real {z | localSlope (sigma v) z (radii Q n L) < 1 - δ} ≤
      64 * (scale Q)^(1-δ) * (40016 / (scale n)^δ)^(L+1) := by
  obtain ⟨Q,hQ⟩ := estimate n
  refine ⟨Q,?_⟩
  intro v L
  let m := level Q n L
  let w := (radius m)^(1-δ)
  have wp : 0 < w := Real.rpow_pos_of_pos (rad_pos _) _
  have b := (GPMassEstimate.slope v (positive Q L hn) (1-δ)).trans (hQ (L+1) v)
  refine ((le_div_iff₀ wp).mpr b).trans_eq ?_
  rw [div_eq_mul_inv,mul_assoc]
  change 64 * ((40016 / scale n)^(L+1) * ((radii Q n L)^(1-δ))⁻¹) = _
  rw [adjust,mul_assoc]

theorem budget (v : Circle) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ → ℝ, Scales r ∧
      (∑' L, sigma v {z | localSlope (sigma v) z (r L) < 1 - δ}) ≠ ∞ := by
  obtain ⟨n,hn,h⟩ := choose_length hδ
  obtain ⟨Q,b⟩ := geometric hn δ
  let t := 40016 / (scale n)^δ
  have ht : 0 ≤ t := div_nonneg (by norm_num) (Real.rpow_pos_of_pos (scale_pos _) _).le
  have lt : t < 1 := (div_lt_one (Real.rpow_pos_of_pos (scale_pos n) _)).mpr h
  have sum : Summable (fun L : ℕ => (64 * (scale Q)^(1-δ) * t) * t^L) :=
    (summable_geometric_of_lt_one ht lt).mul_left _
  refine ⟨radii Q n,regular Q hn,ne_top_of_le_ne_top sum.tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum fun L => ?_)⟩
  let A := {z | localSlope (sigma v) z (radii Q n L) < 1 - δ}
  have eq : sigma v A = ENNReal.ofReal ((sigma v).real A) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  change sigma v A ≤ _
  rw [eq]
  refine ENNReal.ofReal_le_ofReal ((b v L).trans_eq ?_)
  change 64 * (scale Q)^(1-δ) * t^(L+1) = _
  rw [pow_succ',← mul_assoc]

/-- No exceptional direction and no projection-dimension hypothesis.
The exceptional null set of scalar points may depend on v. -/
theorem line (v : Circle) : exactLocal (sigma v) 1 := by
  have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact GPLineUpper.full _ (of_budgets _ (fun j : ℕ => ((j : ℝ)+1)⁻¹)
    (tendsto_inv_atTop_zero.comp ht) (fun _ => budget v (by positivity)))

end ConditionalPowers.GPAllDirections
