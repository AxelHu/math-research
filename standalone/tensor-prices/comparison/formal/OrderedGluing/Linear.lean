module

public import OrderedGluing.Gram

@[expose] public section

/-!
# Linear dependence on the atom floor in the six-readout example

The three cyclic columns give a direct bound for a whole matrix
block. Every active command has a deficit of at least d²/27 in the
block estimate, where d is the chordal distance of z³ from 1.
-/

noncomputable section
open scoped ComplexConjugate

namespace OrderedPhases.Power.Six

theorem gram_self (z : Circle) (x u : F) : gram uniform (ternary z x) u u = 1 := by
  simp only [gram, ternary, symbol, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Circle.norm_coe, one_pow, Complex.ofReal_one, average_const]

theorem gram_symm (z : Circle) (x u v : F) :
    ‖gram uniform (ternary z x) u v‖ = ‖gram uniform (ternary z x) v u‖ := by
  rw [← Complex.norm_conj, gram, gram, average_conj]
  simp only [map_mul, starRingEnd_self_apply, mul_comm]

theorem energy_ternary (z : Circle) (x : F) :
    energy uniform uniform (ternary z x) ≤ 1 - 2 * chord (z^3)^2 / 27 := by
  let r := chord (z^3)^2 / 9
  have hcases : ∀ u v : F, u = v ∨ u = v + 1 ∨ v = u + 1 := by decide
  have h (u v : F) :
      ‖gram uniform (ternary z x) u v‖ ≤ (if u = v then r else 0) + (1-r) := by
    by_cases he : u = v
    · rw [ite_eq_left he, he, gram_self, norm_one]
      linarith
    rw [ite_eq_right he, zero_add]
    rcases (hcases u v).resolve_left he with hl | hr
    · rw [hl]
      exact off_diag z x v
    rw [hr, gram_symm]
    exact off_diag z x u
  have row (u : F) :
      avg uniform (fun v => (if u = v then r else 0) + (1-r)) =
        1 - 2 * chord (z^3)^2 / 27 := by
    have e : avg uniform (fun v => if u = v then r else 0) = (1/3)*r := by
      simp [avg, uniform, mul_ite]
    rw [avg, show ∑ v, uniform.mass v * ((if u = v then r else 0) + (1-r)) =
      avg uniform (fun v => if u = v then r else 0) + avg uniform (fun _ => 1-r) by
        simp only [avg, mul_add, Finset.sum_add_distrib]]
    rw [e, avg_const]
    unfold r
    ring
  refine (avg_mono uniform fun u => avg_mono uniform (h u)).trans ?_
  simp only [row, avg_const, le_refl]

def cap (z : Circle) (c : Command) := if c.1 then 1 - chord (z^3)^2 / 27 else 1

theorem cap_nonneg (z : Circle) (c : Command) : 0 ≤ cap z c := by
  unfold cap
  split
  · linarith [(energy_nonneg _ _ _).trans (energy_ternary z 0)]
  exact zero_le_one

theorem energy_cap (z : Circle) (c : Command) :
    energy uniform uniform (matrix shift (phase z) c) ≤ cap z c ^ 2 := by
  unfold cap
  split
  next hc =>
    have he : matrix shift (phase z) c = ternary z c.2.1 := by
      funext t u
      simp only [matrix, shift, hc, ite_true, phase, disp, ternary, symbol, Prod.fst_add]
    rw [he]
    apply (energy_ternary z c.2.1).trans
    nlinarith [sq_nonneg (chord (z^3)^2 / 27)]
  next hc =>
    simp only [energy, gram, matrix, shift, ite_eq_right hc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, Complex.ofReal_one,
      average_const, norm_one, avg_const, le_refl]

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : I → Law X) (z : I → Circle) {τ : ℝ}

/-- No identical-distribution or repeated-phase assumption. -/
theorem product_decay (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    joint readout μ (fun i => phase (z i)) ≤ ∏ i, (1-τ*chord (z i ^ 3)^2) := by
  have he := block_bound readout first shift 0 uniform (fun i => phase (z i))
    (fun i => cap (z i)) μ (fun i => commands (μ i) τ ht (hm i)) split
    (fun i => sample _ _ _ _) (fun i => cap_nonneg _) (fun i => energy_cap _)
  exact he.trans_eq (Finset.prod_congr rfl
    (fun i _ => command_avg (μ i) τ ht (hm i) (chord (z i ^ 3)^2)))

theorem linear_decay (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    joint readout μ (fun i => phase (z i)) ≤
      Real.exp (-τ * ∑ i, chord (z i ^ 3)^2) := by
  refine (product_decay μ z ht hm).trans ?_
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    rw [← command_avg (μ i) τ ht (hm i)]
    exact avg_nonneg _ (cap_nonneg _)
  intro i _
  linarith [Real.add_one_le_exp ((-τ) * chord (z i ^ 3)^2)]

end OrderedPhases.Power.Six
