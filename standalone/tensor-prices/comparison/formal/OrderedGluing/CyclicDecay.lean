module

public import OrderedGluing.CyclicSampler

@[expose] public section

/-!
# Two blocks and a cyclic phase

Let ℓ be a cyclic readout. Suppose two directions each advance ℓ
by one and every observed readout kills at least one of the two
directions. The resulting estimate allows different atom floors,
different phases and arbitrary joint tests.
-/

noncomputable section
namespace OrderedPhases.Power.Residues

variable {n : ℕ} [NeZero n] {X J D I : Type} [AddCommGroup X] [AddCommGroup D]
  (ℓ : X →+ ZMod n) (h k : X) (hh : ℓ h = 1) (hk : ℓ k = 1)

def phase (z : Circle) (x : X) := z ^ (ℓ x).val

def cap (n : ℕ) (z : Circle) (p : Bool × X) :=
  if p.1 then 1 - constant n * chord (z^n)^2 else 1

omit [AddCommGroup X] in
theorem cap_nonneg (n : ℕ) [NeZero n] (z : Circle) (p : Bool × X) : 0 ≤ cap n z p := by
  unfold cap
  split
  · exact factor_nonneg _ _
  exact zero_le_one

include hh hk in
theorem cap_energy (z : Circle) (p : Bool × X) :
    energy (uniform n) (uniform n) (matrix (shift n h k) (phase ℓ z) p) ≤ cap n z p ^ 2 := by
  unfold cap
  split
  next hp =>
    have he : matrix (shift n h k) (phase ℓ z) p = table z (ℓ p.2) := by
      funext t u
      simp only [matrix, shift, hp, ite_true, phase, map_add, map_nsmul, hh, hk,
        nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, table, symbol]
    rw [he]
    exact energy_sq _ _
  next hp =>
    simp only [energy, gram, matrix, shift, ite_eq_right hp, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, Complex.ofReal_one,
      average_const, norm_one, avg_const, le_refl]

variable [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  (R : J → X →+ D) (hs : ∀ j, R j h = 0 ∨ R j k = 0)
  (μ : I → Law X) (z : I → Circle) (τ : I → ℝ)
  (ht : ∀ i, 0 ≤ τ i) (hm : ∀ i x, τ i ≤ (μ i).mass x)

include hh hk hs ht hm

theorem product_decay :
    joint (fun j => R j) μ (fun i => phase ℓ (z i)) ≤
      ∏ i, (1 - Fintype.card X * τ i * (constant n * chord (z i ^ n)^2)) := by
  have he := block_bound (fun j => R j) (chosen R k) (shift n h k) 0 (uniform n)
    (fun i => phase ℓ (z i)) (fun i => cap n (z i)) μ
    (fun i => commands (μ i) (τ i) (ht i) (hm i)) (split n R h k hs)
    (fun i => sample _ _ _ _ n h k) (fun i => cap_nonneg _ _)
    (fun i => cap_energy ℓ h k hh hk _)
  exact he.trans_eq (Finset.prod_congr rfl
    (fun i _ => average_cap (μ i) (τ i) (ht i) (hm i) _))

theorem linear_decay :
    joint (fun j => R j) μ (fun i => phase ℓ (z i)) ≤
      Real.exp (-(Fintype.card X * constant n) * ∑ i, τ i * chord (z i ^ n)^2) := by
  refine (product_decay ℓ h k hh hk R hs μ z τ ht hm).trans ?_
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    rw [← average_cap (μ i) (τ i) (ht i) (hm i)]
    exact avg_nonneg _ (cap_nonneg _ _)
  intro i _
  linarith [Real.add_one_le_exp
    (-(Fintype.card X * constant n) * (τ i * chord (z i ^ n)^2))]

end OrderedPhases.Power.Residues
