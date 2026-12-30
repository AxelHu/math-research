module

public import OrderedGluing.Tests
public import OrderedGluing.Tree

@[expose] public section

/-!
# One gluing for the full product game

The supremum is handled by a square-root bound. No maximizing test,
compact answer space, or finiteness hypothesis on D is needed.
-/

noncomputable section

namespace OrderedPhases.Power

open Link

variable {X J D I A : Type}

private theorem rearrange {G : Type} [CommGroup G] (x y z t a b : G) :
    x * y⁻¹ * (z * t⁻¹)⁻¹ * (a * b⁻¹) =
      x * z⁻¹ * a * (y * t⁻¹ * b)⁻¹ := by
  rw [mul_inv, inv_inv, mul_mul_mul_comm x y⁻¹ z⁻¹ t,
    mul_mul_mul_comm (x * z⁻¹) (y⁻¹ * t) a b⁻¹, mul_inv, mul_inv, inv_inv]

theorem Transport.phase_eq {K : X → A} {w : Word X} {t : Word (Link K)}
    (h : Transport K w t) (q : X → Circle) : readWord (phase K q) t = readWord q w := by
  have h₁ := congrArg (FreeGroup.lift q) h.main
  have h₂ := congrArg (FreeGroup.lift q) h.echo
  simp only [map_readWord, FreeGroup.lift_apply_of, map_one] at h₁ h₂
  have he (v : Word (Link K)) : readWord (phase K q) v =
      readWord (fun p => q (fst p)) v * (readWord (fun p => q (snd p)) v)⁻¹ := by
    induction v with
    | nil => simp [readWord]
    | cons a v ih =>
      simp only [readWord, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
      exact rearrange _ _ _ _ _ _
  rw [he, h₁, h₂, inv_one, mul_one]

variable [Fintype X] [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq D]
  (L : J → X → D) (S : J → Prop) [DecidablePred S]
  (μ : I → Law X) (q : I → X → Circle) (hm : ∀ i x, 0 < (μ i).mass x)

theorem payoff_sq (f : J → (I → D) → Ball) :
    ‖payoff (jointReadouts L) (jointLaw μ) (jointPhase q) f‖^2 ≤
      joint (questions L S) (laws (bundle L S) μ hm) (fun i => phase (bundle L S) (q i)) := by
  rw [split_payoff L S f q μ]
  have he := (product_kernel (bundle L S) μ hm).cauchy (deleted L S f)
    (visible L S f q) (deleted_stable L S f) (deleted_bound L S f)
  rw [← product_coupling (bundle L S) μ hm, ← copy_payoff L S f q] at he
  exact he.trans (test_le _ _ _ _)

theorem joint_sq : joint L μ q ^ 2 ≤
    joint (questions L S) (laws (bundle L S) μ hm) (fun i => phase (bundle L S) (q i)) := by
  let b := joint (questions L S) (laws (bundle L S) μ hm) (fun i => phase (bundle L S) (q i))
  have hb : 0 ≤ b := value_nonneg _ _ _
  have h : joint L μ q ≤ Real.sqrt b := by
    have : Nonempty (J → (I → D) → Ball) := ⟨fun _ _ => neutral⟩
    exact ciSup_le fun f => Real.le_sqrt_of_sq_le (payoff_sq L S μ q hm f)
  exact (pow_le_pow_left₀ (value_nonneg _ _ _) h 2).trans_eq (Real.sq_sqrt hb)

end OrderedPhases.Power
