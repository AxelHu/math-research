import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! A Taylor remainder with the actual multivariate Fréchet coefficients,
obtained by restricting to a straight line and applying the real
one-variable estimate. The $(M+1)$st derivative need only be bounded
along the line segment used in the estimate. -/
noncomputable section
namespace MultiplicativeConvolutions.DirectionalTaylorRemainder
open Set Filter Topology Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedDeriv_along_line (f : E→ℝ) (x v : E) {n : ℕ}
    (hf : ContDiff ℝ n f) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ=>f (x+s • v)) t =
      iteratedFDeriv ℝ n f (x+t • v) (fun _=>v) := by
  let L : ℝ→L[ℝ] E := (1 : ℝ→L[ℝ] ℝ).smulRight v
  let F (z : E) := f (x+z)
  have hF : ContDiff ℝ n F := hf.comp (contDiff_const.add contDiff_id)
  have eq : (fun s : ℝ=>f (x+s • v)) = F ∘ L := rfl
  rw [eq,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hF t le_rfl]
  have hD : iteratedFDeriv ℝ n F (L t)=iteratedFDeriv ℝ n f (x+t • v) :=
    iteratedFDeriv_comp_add_left n x (L t)
  rw [hD]
  simp [L,ContinuousMultilinearMap.compContinuousLinearMap_apply]

def taylorDiagonal (f : E→ℝ) (N : ℕ) (x v : E) : ℝ :=
  ∑ n∈Finset.range (N+1), ((n.factorial:ℝ)⁻¹) * iteratedFDeriv ℝ n f x (fun _=>v)

theorem directional_taylor_remainder (f : E→ℝ) (x v : E) {M : ℕ}
    (hf : ContDiff ℝ (M+1:ℕ) f) {L : ℝ}
    (hL : ∀ t∈Set.Icc (0:ℝ) 1,‖iteratedFDeriv ℝ (M+1) f (x+t • v)‖≤L) :
    ‖f (x+v)-taylorDiagonal f M x v‖ ≤ L*‖v‖^(M+1)/(M.factorial:ℝ) := by
  let g (t : ℝ) := f (x+t • v)
  let S := Set.Icc (0:ℝ) 1
  have hG : ContDiff ℝ (M+1:ℕ) g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hD (n : ℕ) (hn : n≤M+1) (t : ℝ) (ht : t∈S) :
      iteratedDerivWithin n g S t=iteratedFDeriv ℝ n f (x+t • v) (fun _=>v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hG.of_le (by exact_mod_cast hn)).contDiffAt ht]
    exact iteratedDeriv_along_line f x v (hf.of_le (by exact_mod_cast hn)) t
  have hd (t : ℝ) (ht : t∈S) :
      ‖iteratedDerivWithin (M+1) g S t‖≤L*‖v‖^(M+1) := by
    rw [hD _ le_rfl t ht]
    refine ((iteratedFDeriv ℝ (M+1) f (x+t • v)).le_opNorm _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hL t ht) (by positivity)
  have eq (n : ℕ) (hn : n≤M) :
      taylorWithinEval g n S 0 1=taylorDiagonal f n x v := by
    induction n with
    | zero =>
      simp [taylorDiagonal,g,iteratedFDeriv_zero_apply]
    | succ n ih =>
      rw [taylorWithinEval_succ,ih (n.le_succ.trans hn)]
      simp only [taylorDiagonal, sub_zero, one_pow, mul_one, smul_eq_mul]
      rw [hD _ (hn.trans (Nat.le_succ _)) 0 (by simp [S]),zero_smul,add_zero]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have R := taylor_mean_remainder_bound (f:=g) (n:=M) (a:=0) (b:=1) (x:=1)
    zero_le_one hG.contDiffOn (by norm_num) hd
  rw [eq M le_rfl] at R
  simpa [g] using R


end MultiplicativeConvolutions.DirectionalTaylorRemainder
