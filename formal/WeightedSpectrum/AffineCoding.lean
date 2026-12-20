import WeightedSpectrum.AffineStream
import WeightedSpectrum.AffineLaw

/-! The coding map as the measurable pointwise limit of the actual
finite endpoint maps. Convergence holds for every address. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Filter MeasureTheory Set
open scoped Topology

instance : MeasurableSpace Letter := ⊤
instance : MeasurableSingletonClass Letter := ⟨fun _ => trivial⟩

namespace System
variable (S : System)

abbrev Symbol := ↥S.alphabet
abbrev Address := ℕ → S.Symbol

def endpoint : ℕ → S.Address → ℝ
  | 0, _ => 0
  | n+1, z => S.letter (z 0).val (endpoint n (fun i => z (i+1)))

theorem endpoint_word (z : S.Address) (n : ℕ) :
    S.endpoint n z = S.act (List.ofFn fun i : Fin n => (z i.val).val) 0 := by
  induction n generalizing z with
  | zero => simp [endpoint]
  | succ n ih =>
    rw [endpoint, List.ofFn_succ, act_cons]
    exact congrArg _ (ih _)

theorem endpoint_range (z : S.Address) (n : ℕ) :
    S.endpoint n z ∈ Icc (0 : ℝ) 2 := by
  induction n generalizing z with
  | zero => simp [endpoint]
  | succ n ih =>
    rw [endpoint]
    exact S.letter_range (S.mem_alphabet.mp (z 0).property) (ih _)

theorem letter_lipschitz (e : Letter) (x y : ℝ) :
    dist (S.letter e x) (S.letter e y) ≤ 2/3 * dist x y := by
  have he : S.letter e x - S.letter e y = S.factor e * (x-y) := by
    cases e <;> simp only [letter, factor, highRatio, lowRatio] <;> ring
  rw [Real.dist_eq, Real.dist_eq, he, abs_mul, abs_of_pos (S.factor_bounds e).1]
  exact mul_le_mul_of_nonneg_right (S.factor_bounds e).2.1 (abs_nonneg _)

theorem endpoint_variation (z : S.Address) (n : ℕ) :
    dist (S.endpoint n z) (S.endpoint (n+1) z) ≤ 2 * (2/3 : ℝ)^n := by
  induction n generalizing z with
  | zero =>
    obtain ⟨h₀,h₂⟩ := S.endpoint_range z 1
    rw [endpoint, dist_zero_left, Real.norm_eq_abs, abs_of_nonneg h₀, pow_zero, mul_one]
    exact h₂
  | succ n ih =>
    let y : S.Address := fun i => z (i+1)
    refine (S.letter_lipschitz (z 0).val (S.endpoint n y) (S.endpoint (n+1) y)).trans ?_
    rw [pow_succ', mul_left_comm (2 : ℝ) (2/3)]
    exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)

theorem endpoint_cauchy (z : S.Address) :
    CauchySeq (fun n => S.endpoint n z) :=
  cauchySeq_of_le_geometric (2/3) 2 (by norm_num) (S.endpoint_variation z)

def code (z : S.Address) : ℝ :=
  (cauchySeq_tendsto_of_complete (S.endpoint_cauchy z)).choose

theorem endpoint_limit (z : S.Address) :
    Tendsto (fun n => S.endpoint n z) atTop (𝓝 (S.code z)) :=
  (cauchySeq_tendsto_of_complete (S.endpoint_cauchy z)).choose_spec

theorem code_range (z : S.Address) : S.code z ∈ Icc (0 : ℝ) 2 :=
  isClosed_Icc.mem_of_tendsto (S.endpoint_limit z) (Eventually.of_forall (S.endpoint_range z))

theorem endpoint_measurable (n : ℕ) : Measurable (S.endpoint n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun p : S.Symbol × ℝ => S.letter p.1.val p.2) :=
      measurable_from_prod_countable_right fun e => (S.letter_continuous e.val).measurable
    have ht : Measurable (fun z : S.Address => fun i => z (i+1)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)
    exact hm.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

theorem code_measurable : Measurable S.code :=
  measurable_of_tendsto_metrizable S.endpoint_measurable
    (tendsto_pi_nhds.mpr S.endpoint_limit)

theorem code_prepend (e : S.Symbol) (z : S.Address) :
    S.code (prependLetter (e,z)) = S.letter e.val (S.code z) := by
  have h := (S.endpoint_limit (prependLetter (e,z))).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h (((S.letter_continuous e.val).tendsto _).comp (S.endpoint_limit z))

end System
end WeightedSpectrum.Affine
