import KleinCorrelations.Result

/-! # Transfer to complex commuting observables

Local matrices are complex linear and self-adjoint. We compare their
losses on the realification, without imposing tensor-product structure
on the competing strategy.
-/

noncomputable section

namespace KleinCorrelations

variable {X J Q E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure ComplexStrategy (J Q E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  A : J → Q → Module.End ℂ E
  invol : ∀ j s, A j s * A j s = 1
  symm : ∀ j s, (A j s).IsSymmetric
  cross : ∀ i j, i ≠ j → ∀ s t, Commute (A i s) (A j t)
  state : E
  unit : ‖state‖ = 1

/-- The complex loss is stated directly using unsigned joint products. -/
def complexLoss [Fintype X] [Fintype J] (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ)
    (S : ComplexStrategy J Q E) : ℝ :=
  ∑ x, μ x * ((1 - (-1 : ℝ) ^ b x *
    (inner ℂ S.state (joint L S.A Finset.univ.toList x S.state)).re) / 2)

section Realification

local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
local instance : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E

def ComplexStrategy.realify (S : ComplexStrategy J Q E) : Strategy J Q E where
  A j s := (S.A j s).restrictScalars ℝ
  invol j s := LinearMap.ext (fun v => LinearMap.congr_fun (S.invol j s) v)
  symm j s := (S.symm j s).restrictScalars
  cross i j h s t := LinearMap.ext (fun v => LinearMap.congr_fun (S.cross i j h s t).eq v)
  state := S.state
  unit := S.unit

lemma joint_real (L : J → X → Q) (S : ComplexStrategy J Q E) (x : X) (js : List J) (v : E) :
    joint L S.realify.A js x v = joint L S.A js x v := by
  unfold joint
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    rfl

lemma loss_real [Fintype X] [Fintype J] (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ)
    (S : ComplexStrategy J Q E) :
    complexLoss L b μ S = gameLoss L b μ S.realify := by
  unfold complexLoss gameLoss opLoss
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [signed, LinearMap.smul_apply, real_inner_smul_right, joint_real, real_inner_eq_re_inner ℂ]
  rfl

end Realification

variable [Fintype J] [DecidableEq J] [Nonempty J]

def GHZ.complexStrategy (θ : J → Q → ℝ) : ComplexStrategy J Q (GHZ.Space J) where
  A j s := GHZ.complexOp j (θ j s)
  invol j s := LinearMap.ext (fun v => LinearMap.congr_fun (GHZ.op_sq j (θ j s)) v)
  symm j s := GHZ.complex_symmetric j (θ j s)
  cross i j h s t :=
    LinearMap.ext (fun v => LinearMap.congr_fun (GHZ.op_cross i j h (θ i s) (θ j t)).eq v)
  state := GHZ.state J
  unit := GHZ.unit

lemma GHZ.complex_expectation (t : J → ℝ) :
    (inner ℂ (GHZ.state J)
      ((Finset.univ.toList.map (fun j => GHZ.complexOp j (t j))).prod (GHZ.state J))).re =
      Real.cos (∑ j, t j) := by
  have hp (js : List J) : (js.map (fun j => GHZ.complexOp j (t j))).prod (GHZ.state J) =
      (js.map (fun j => GHZ.op j (t j))).prod (GHZ.state J) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
      rfl
  rw [hp, ← GHZ.expectation t, PiLp.inner_apply, PiLp.inner_apply]
  simp [Complex.inner, RCLike.inner_apply]

variable [Fintype X]

theorem GHZ.complex_loss_eq (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) (θ : J → Q → ℝ) :
    complexLoss L b μ (GHZ.complexStrategy θ) = phaseLoss L b μ θ := by
  unfold complexLoss phaseLoss
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (inner ℂ (GHZ.complexStrategy θ).state
      (joint L (GHZ.complexStrategy θ).A Finset.univ.toList x
        (GHZ.complexStrategy θ).state)).re = Real.cos (∑ j, θ j (L j x)) :=
    GHZ.complex_expectation (fun j => θ j (L j x))
  rw [he]

universe u

/-- A complex tensor-product witness versus all complex commuting strategies. -/
theorem Optimal.complex {L : J → X → Q} {b : X → ℤ} {μ : X → ℝ} {v : ℝ}
    (h : Optimal.{u} L b μ v) :
    (∃ θ, complexLoss L b μ (GHZ.complexStrategy θ) = v) ∧
    ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      (S : ComplexStrategy J Q F), v ≤ complexLoss L b μ S := by
  obtain ⟨θ, hθ⟩ := h.1.1
  refine ⟨⟨θ, (GHZ.complex_loss_eq L b μ θ).trans hθ⟩, ?_⟩
  intro F _ _ S
  letI := InnerProductSpace.rclikeToReal ℂ F
  rw [loss_real]
  exact h.2.2 F S.realify

end KleinCorrelations
