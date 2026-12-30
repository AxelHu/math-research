module
public import PriceTransfer.Bernoulli

@[expose] public section

/-!
# A slice witness and the exact shift deficit

The free-coordinate parametrization is the linear algebra input.
Its deficit loss depends only on the number of omitted pairs and
the squared sizes of the perturbations.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {W : Type*} [AddCommGroup W] [Fintype W]

/-- A pointwise perturbation of one by a unit phase. -/
structure Close (a : W → ℂ) (ε : ℝ) : Prop where
  unit : ∀ w, ‖a w‖ = 1
  near : ∀ w, ‖a w - 1‖ ≤ ε

def shifted (a b : W → ℂ) (v w : W) := a w * b (w + v)

def deficit (a b : W → ℂ) :=
  1 - univ.sup' univ_nonempty (fun v => ‖𝔼 w, shifted a b v w‖ ^ 2)

variable {a b : W → ℂ} {ε : ℝ}

omit [Fintype W] in
lemma Close.mul (ha : Close a ε) (hb : Close b ε) (v : W) :
    Close (shifted a b v) (2 * ε) := by
  constructor
  · intro w
    simp [shifted, ha.unit, hb.unit]
  intro w
  rw [show shifted a b v w - 1 = a w * (b (w + v) - 1) + (a w - 1) by
    unfold shifted
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, ha.unit, one_mul, two_mul]
  exact add_le_add (hb.near _) (ha.near _)

lemma deficit_bounds (ha : Close a ε) (hb : Close b ε) :
    0 ≤ deficit a b ∧ deficit a b ≤ 1 ∧ deficit a b ≤ (2 * ε) ^ 2 := by
  classical
  have he (v : W) :
      1 - ‖𝔼 w, shifted a b v w‖ ^ 2 =
        ∑ ψ ∈ univ.erase 0, ‖fourier (shifted a b v) ψ‖ ^ 2 := by
    have hm := sum_erase_add univ (fun ψ => ‖fourier (shifted a b v) ψ‖ ^ 2)
      (mem_univ 0)
    rw [parseval, show (𝔼 x, ‖shifted a b v x‖ ^ 2) = 1 by
      simp [(ha.mul hb v).unit]] at hm
    exact sub_eq_of_eq_add (by simpa [fourier] using hm.symm)
  have hp : deficit a b ≤ 1 - ‖𝔼 w, shifted a b 0 w‖ ^ 2 :=
    sub_le_sub_left (le_sup' (fun v => ‖𝔼 w, shifted a b v w‖ ^ 2) (mem_univ 0)) _
  refine ⟨sub_nonneg.mpr ?_, hp.trans (sub_le_self _ (sq_nonneg _)), hp.trans ?_⟩
  · apply sup'_le
    intro v _
    exact sub_nonneg.mp ((he v).symm ▸ (sum_nonneg (fun _ _ => sq_nonneg _)))
  · rw [he]
    exact spectral_small _ (ha.mul hb _).near

lemma deficit_peak (ha : Close a ε) (hb : Close b ε) (he : 2 * (2 * ε) ≤ 1)
    (v : W) (ψ : Dual W) :
    ‖fourier (shifted a b v) ψ‖ ≤ Real.exp (-(deficit a b) / 2) := by
  rw [Real.exp_half]
  refine (near_one_peak _ (ha.mul hb v).near he ψ).trans
    (Real.le_sqrt_of_sq_le ?_)
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [deficit, neg_sub, sub_add_cancel]
  exact le_sup' (fun w => ‖𝔼 x, shifted a b w x‖ ^ 2) (mem_univ v)

variable {I : Type*} [LinearOrder I] [Fintype I] {Y : Type*} [Fintype Y]

/-- A choice of free coordinates on one slice. The two functions
of the pivot variables may depend on the whole slice. -/
structure Pivot (a b : I → W → ℂ) (s : I → Bool) (F : Y → ℂ) (K : ℕ) where
  J : Finset I
  active : J ⊆ univ.filter (fun i => s i = false)
  omitted : ((univ.filter (fun i => s i = false)) \ J).card ≤ K
  Z : Type
  [group : AddCommGroup Z]
  [fin : Fintype Z]
  L : (J → W) →+ Z
  param : Y ≃ ((J → W) × Z)
  g : Z → ℂ
  h : Z → ℂ
  hg : ∀ z, ‖g z‖ ≤ 1
  hh : ∀ z, ‖h z‖ ≤ 1
  shift : J → W
  value : ∀ x z, F (param.symm (x,z)) =
    many (fun i : J => shifted (a i) (b i) (shift i)) x * (g (z + L x) * h z)

attribute [instance] Pivot.group Pivot.fin

omit [LinearOrder I] in
lemma penalty_eq (r : I → ℝ) (s : I → Bool) :
    penalty r s = Real.exp (-(∑ i with s i = false, r i)) := by
  rw [penalty, ← sum_neg_distrib, Real.exp_sum, prod_filter]
  apply prod_congr rfl
  intro i _
  cases s i <;> simp

theorem Pivot.estimate {a b : I → W → ℂ} {s : I → Bool} {F : Y → ℂ} {K : ℕ}
    (P : Pivot a b s F K)
    (ha : ∀ i, Close (a i) ε) (hb : ∀ i, Close (b i) ε) (he : 2 * (2 * ε) ≤ 1) :
    ‖𝔼 y, F y‖ ^ 2 ≤
      Real.exp (K * (2 * ε) ^ 2) * penalty (fun i => deficit (a i) (b i)) s := by
  let r i := deficit (a i) (b i)
  let U := univ.filter (fun i => s i = false)
  have hcost : ∑ i ∈ U \ P.J, r i ≤ K * (2 * ε) ^ 2 := by
    refine (sum_le_card_nsmul _ _ _ (fun i _ => (deficit_bounds (ha i) (hb i)).2.2)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.omitted) (sq_nonneg _)
  have hsum : ∑ i ∈ U, r i = (∑ i ∈ U \ P.J, r i) + ∑ i ∈ P.J, r i :=
    (sum_sdiff P.active).symm
  have hbound : ‖𝔼 y, F y‖ ≤ ∏ i : P.J, Real.exp (-r i / 2) := by
    let _ : DecidableEq (↥P.J) := LinearOrder.toDecidableEq
    rw [Fintype.expect_equiv P.param F (fun p => F (P.param.symm p))
      (fun y => by simp), ← univ_product_univ, expect_product]
    simp only [P.value]
    exact slice_product (I := ↥P.J) (fun i => shifted (a i) (b i) (P.shift i))
      P.g P.h P.L P.hg P.hh (fun i => Real.exp (-r i / 2))
      (fun _ => (Real.exp_pos _).le) (fun i => deficit_peak (ha i) (hb i) he (P.shift i))
  refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
  rw [penalty_eq, ← Real.exp_sum, sq, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, ← sum_div, sum_neg_distrib]
  change - (∑ i : P.J, r i) / 2 + - (∑ i : P.J, r i) / 2 ≤
    K * (2 * ε) ^ 2 + -(∑ i ∈ U, r i)
  rw [show (∑ i : P.J, r i) = ∑ i ∈ P.J, r i from P.J.sum_attach r]
  linarith

end
end PhasePrices.Transfer
