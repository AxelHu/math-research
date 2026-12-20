import TwoLines.Digits
import TwoLines.System
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Measurable coding of the self-conformal law

The finite-prefix approximants start at zero. Their uniform geometric
successive-difference bound yields a coding map on the entire real line.
Only its restriction to [0,1) is used to define the probability law.
-/

namespace TwoLines

noncomputable section

open Set Filter Topology

theorem f_measurable {N : ℕ} (i : Letter N) : Measurable (f i) := by
  unfold f value T denom H
  fun_prop

variable (N : ℕ) [NeZero N]

def approximant : ℕ → ℝ → ℂ
  | 0, _ => 0
  | n + 1, x => f (digit N x) (approximant n (shift N x))

theorem approximant_measurable (n : ℕ) : Measurable (approximant N n) := by
  have ha : Measurable (fun p : Letter N × ℂ => f p.1 p.2) :=
    measurable_from_prod_countable_right fun i => f_measurable i
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm := ha.comp ((digit_measurable N).prodMk (ih.comp (shift_measurable N)))
    change Measurable (fun x => f (digit N x) (approximant N n (shift N x)))
    exact hm

theorem approximant_mem (n : ℕ) (x : ℝ) : approximant N n x ∈ box := by
  induction n generalizing x with
  | zero => exact U_subset_box zero_mem_U
  | succ n ih => exact f_mem_box _ (ih _)

theorem approximant_step (n : ℕ) (x : ℝ) :
    dist (approximant N n x) (approximant N (n+1) x) ≤ 1 * (1/20)^n := by
  rw [dist_eq_norm]
  induction n generalizing x with
  | zero =>
    rw [approximant, approximant, zero_sub, norm_neg, pow_zero, mul_one]
    exact (f_norm_lt _ (approximant_mem N 0 _)).le
  | succ n ih =>
    change ‖f (digit N x) (approximant N n (shift N x)) -
      f (digit N x) (approximant N (n+1) (shift N x))‖ ≤ _
    refine (f_contract _ (approximant_mem N n _) (approximant_mem N (n+1) _)).trans ?_
    rw [one_mul, pow_succ']
    simpa using mul_le_mul_of_nonneg_left (ih (shift N x)) (by norm_num : (0 : ℝ) ≤ 1/20)

def code (x : ℝ) := limUnder atTop (fun n => approximant N n x)

theorem approximant_tendsto (x : ℝ) :
    Tendsto (fun n => approximant N n x) atTop (𝓝 (code N x)) := by
  apply tendsto_nhds_limUnder
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/20) 1
    (by norm_num) (fun n => approximant_step N n x))

theorem code_measurable : Measurable (code N) :=
  measurable_of_tendsto_metrizable (approximant_measurable N)
    (tendsto_pi_nhds.mpr (approximant_tendsto N))

theorem code_mem (x : ℝ) : code N x ∈ box :=
  isClosed_box.mem_of_tendsto (approximant_tendsto N x)
    (Eventually.of_forall fun n => approximant_mem N n x)

theorem code_eq (x : ℝ) :
    code N x = f (digit N x) (code N (shift N x)) := by
  have hn := (tendsto_add_atTop_iff_nat 1).mpr (approximant_tendsto N x)
  have hs := (f_hasDerivAt (digit N x) (code_mem N (shift N x))).continuousAt.tendsto.comp
    (approximant_tendsto N (shift N x))
  exact tendsto_nhds_unique hn hs

theorem code_mem_U (x : ℝ) : code N x ∈ U := by
  rw [code_eq]
  exact f_mem_U _ (code_mem N _)

theorem code_insertDigit (i : Letter N) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    code N (insertDigit i x) = f i (code N x) := by
  rw [code_eq, digit_insertDigit i hx, shift_insertDigit i hx]

theorem code_invEq : invEq N (code N '' Ico (0 : ℝ) 1) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨digit N x, _, mem_image_of_mem _ (shift_mem N hx), (code_eq N x).symm⟩
  · intro h
    obtain ⟨i, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion.mp h
    exact ⟨insertDigit i x, insertDigit_mem i hx, code_insertDigit N i hx⟩

end
end TwoLines
