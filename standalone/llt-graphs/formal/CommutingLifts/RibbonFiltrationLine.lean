module

public import CommutingLifts.RibbonFiltrationAxis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pairing two endpoints on a moving line

For every scalar observation on a tensor square, restrict both inputs
to the same line. Moving the first endpoint and then taking a step in
the second produces a bivariate polynomial. Its coefficients in the
step variable are the observations of the translated jet generators.
-/

@[expose] public section

namespace CommutingLifts.RibbonFiltration
noncomputable section

open Polynomial Finset
open scoped Classical

open TensorProduct
open scoped TensorProduct

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]

/-- The coefficients of the given parametrization on each affine line. -/
def Expansion (K : Type*) [Field K] [Module K W] [Module K V]
    (v : W → V) (c : W → W → ℕ → V) (n : ℕ) : Prop :=
  ∀ (x z : W) (t : K), v (x + t • z) = ∑ i ∈ range (n+1), t^i • c x z i

/-- Coefficients of orders strictly below k in the second slot. -/
def jets (K : Type*) [Field K] [Module K V] (v : W → V) (c : W → W → ℕ → V)
    (n k : ℕ) : Submodule K (V ⊗[K] V) :=
  Submodule.span K {w | ∃ x z i, i ≤ n ∧ i < k ∧ w = v x ⊗ₜ[K] c x z i}

variable {n : ℕ} {v : W → V} {c : W → W → ℕ → V}
    (h : Expansion K v c n) (L : Module.Dual K (V ⊗[K] V))


def pair (n : ℕ) (u : ℕ → V) : K[X][X] :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    C ((X : K[X])^i * C (L (u i ⊗ₜ[K] u j))) * (C X + X)^j

theorem pair_eval (n : ℕ) (u : ℕ → V) (a b : K) :
    (fiber (pair L n u) a).eval b =
      L ((∑ i ∈ range (n+1), a^i • u i) ⊗ₜ[K]
        (∑ j ∈ range (n+1), (a+b)^j • u j)) := by
  unfold fiber pair
  rw [sum_tmul]
  simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,map_C,map_X,eval_finsetSum,eval_mul,eval_pow,
    eval_C,eval_X,eval_add,map_sum,tmul_sum,tmul_smul,← smul_tmul',map_smul,
    smul_eq_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change ((eval a (X^i * C _)) * (eval a X + b)^j) = _
  rw [eval_mul,eval_pow,eval_X,eval_C,mul_comm _ ((a+b)^j)]

variable [Infinite K]

include h in
theorem pair_fiber (x z : W) (a : K) :
    fiber (pair L n (c x z)) a =
      observe n (fun j => L (v (x+a • z) ⊗ₜ[K] c (x+a • z) z j)) := by
  apply Polynomial.funext
  intro b
  rw [pair_eval,← h x z a,← h x z (a+b),add_smul,← add_assoc,h (x+a • z) z b,
    observe_eval,tmul_sum]
  simp only [map_sum,tmul_smul,map_smul,smul_eq_mul]

include h in
theorem pair_back (x z : W) :
    (pair L n (c x z)).eval (-X) =
      observe n (fun j => L (c x z j ⊗ₜ[K] v x)) := by
  apply Polynomial.funext
  intro a
  rw [reverse_eval,pair_eval,← h x z (a + -a),add_neg_cancel,zero_smul,add_zero,
    observe_eval,sum_tmul]
  simp only [map_sum,← smul_tmul',map_smul,smul_eq_mul]

include h in
theorem pair_sign {k : ℕ} (hk : k ≤ n) (hL : L ∈ (jets K v c n k).dualAnnihilator)
    (x z : W) :
    L (c x z k ⊗ₜ[K] v x) = (-1 : K)^k * L (v x ⊗ₜ[K] c x z k) := by
  have hd : X^k ∣ pair L n (c x z) := by
    apply fiber_divisibility
    intro a j hj
    have hjn := hj.le.trans hk
    rw [pair_fiber h,observe_coeff n _ hjn]
    exact (Submodule.mem_dualAnnihilator L).mp hL _
      (Submodule.subset_span ⟨_,_,j,hjn,hj,rfl⟩)
  have e := axis_sign hd
  rw [pair_back h,pair_fiber h,observe_coeff n _ hk,observe_coeff n _ hk,
    zero_smul,add_zero] at e
  exact e

end
end CommutingLifts.RibbonFiltration
