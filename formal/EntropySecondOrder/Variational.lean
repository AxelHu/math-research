import EntropySecondOrder.Table
import EntropySecondOrder.Column

/-!
# Completing the square for the penalized projection

The scaled cost is r times the cost in the paper. The constant mode in the
test is harmless, as all positive posterior modes are centered.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

variable {Ω : Type*} [Fintype Ω]
namespace Table
variable {S : Signal Ω} (T : Table S) {d : ℕ}

open Contraction

variable {r : ℝ}

def best (r : ℝ) (v : V d) := T.synth (r • Contraction.resolvent (T.K d) r v)

def A (d : ℕ) (r : ℝ) := adjust (T.K d) r

theorem best_block (r : ℝ) (v : V d) :
    S.block d (T.best r v) = T.A d r v := by
  rw [best,T.synth_coeff,map_smul]
  rfl

theorem best_test (r : ℝ) (v : V d) : T.Test (T.best r v) := T.synth_test _

theorem best_resolve (hr : 0 < r) (v : V d) :
    r • Contraction.resolvent (T.K d) r v - (1-r) • T.A d r v = r • v := by
  rw [A,adjust_apply,smul_comm (1-r) r,← smul_sub,(T.contraction d).solve hr]

theorem best_centered (r : ℝ) (v : V d) : S.coeff (T.best r v) 0 = 0 :=
  T.synth_centered _

theorem best_pair (hr : 0 < r) (v : V d) {F : Ω → H} (hF : T.Test F) :
    S.pair (T.best r v) F - (1-r) * ⟪T.A d r v,S.block d F⟫ =
      r * ⟪v,S.block d F⟫ := by
  rw [best,T.synth_pair _ hF,← real_inner_smul_left,← inner_sub_left,
    T.best_resolve hr,real_inner_smul_left]

theorem best_cost (hr : 0 < r) (v : V d) :
    S.cost d r (T.best r v) = r * ⟪v,T.A d r v⟫ := by
  have h := T.best_pair hr v (T.best_test r v)
  rw [T.best_block] at h
  rw [Signal.cost,S.kept_split,T.best_block,T.best_centered,zero_pow (by decide),add_zero]
  exact h

theorem best_residual (hr : 0 < r) (v : V d) {F : Ω → H} (hF : T.Test F) :
    S.cost d r (F - T.best r v) = S.cost d r F + r * ⟪v,T.A d r v⟫ -
      2*r * ⟪v,S.block d F⟫ := by
  have he : S.block d (F - T.best r v) = S.block d F - T.A d r v := by
    rw [← T.best_block]
    apply PiLp.ext
    intro i
    exact S.coeff_sub _ _ _
  have h := T.best_cost hr v
  rw [Signal.cost,S.kept_split,T.best_block,T.best_centered] at h
  rw [Signal.cost,S.kept_split,he,S.coeff_sub,T.best_centered,S.pair_sub,
    S.pair_sub_right,S.pair_sub_right,S.pair_symm F (T.best r v),
    inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_comm (T.A d r v) (S.block d F),Signal.cost,S.kept_split]
  linarith only [h,T.best_pair hr v hF]

theorem cost_bound (hr : 0 < r) (v : V d) {F : Ω → H} (hF : T.Test F) :
    2*r*⟪v,S.block d F⟫ - r * ⟪v,T.A d r v⟫ ≤ S.cost d r F := by
  have h := S.cost_nonneg d hr.le (F - T.best r v)
  rw [T.best_residual hr v hF] at h
  linarith only [h]

theorem first_bound (hr : 0 < r) {F : Ω → H} (hF : T.Test F)
    (hx : 0 < (frame d).x (T.A d r)) :
    r * S.coeff F 1 ^ 2 ≤ (frame d).x (T.A d r) * S.cost d r F := by
  let x := (frame d).x (T.A d r)
  let c := S.coeff F 1
  have h := T.cost_bound hr ((c/x) • (frame d).e) hF
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right] at h
  have he : ⟪(frame d).e,S.block d F⟫ = c := axis_inner (0 : I d) (S.block d F)
  rw [he] at h
  change 2*r*(c/x*c) - r*(c/x*(c/x*x)) ≤ S.cost d r F at h
  have hn : x ≠ 0 := ne_of_gt hx
  rw [div_mul_cancel₀ _ hn] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h hx.le)
  change r*c^2 ≤ x*(2*r*(c/x*c)-r*(c/x*c))
  exact le_of_eq (by field_simp; ring)

end Table
end EntropySecondOrder
