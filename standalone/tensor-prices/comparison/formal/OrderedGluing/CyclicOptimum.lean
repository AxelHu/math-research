module

public import OrderedGluing.CyclicSharp

@[expose] public section

/-!
# Exact coefficient for all product instances
-/

noncomputable section
namespace OrderedPhases.Power.Residues

variable {n : ℕ} [NeZero n] {X J D : Type} [AddCommGroup X] [AddCommGroup D]
  [Fintype X] [Fintype J] (ℓ : X →+ ZMod n) (R : J → X →+ D)

def Coefficients : Set ℝ :=
  {c | ∀ (I : Type) [Fintype I] [DecidableEq I] (μ : I → Law X)
      (z : I → Circle) (τ : I → ℝ), (∀ i, 0 ≤ τ i) →
      (∀ i x, τ i ≤ (μ i).mass x) →
      joint (fun j => R j) μ (fun i => phase ℓ (z i)) ≤
        Real.exp (-(Fintype.card X * c) * ∑ i, τ i * chord (z i ^ n)^2)}

theorem optimal (h k : X) (hh : ℓ h = 1) (hk : ℓ k = 1)
    (hs : ∀ j, R j h = 0 ∨ R j k = 0) : IsGreatest (Coefficients ℓ R) (constant n) := by
  constructor
  · intro I _ _ μ z τ ht hm
    exact linear_decay ℓ h k hh hk R hs μ z τ ht hm
  intro c hc
  apply flat_sharp ℓ h hh (fun j => R j)
  intro z
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hu := hc Unit (fun _ => flatLaw X) (fun _ => z)
    (fun _ => 1 / Fintype.card X) (fun _ => by positivity) (fun _ _ => le_rfl)
  have he : -(Fintype.card X * c) * ((1 / Fintype.card X) * chord (z^n)^2) =
      -c * chord (z^n)^2 := by field_simp
  rw [Fintype.sum_unique, he] at hu
  have : Nonempty (J → D → Ball) := ⟨fun _ _ => neutral⟩
  apply ciSup_le
  intro f
  have hv := test_le (jointReadouts (fun j => R j))
    (jointLaw fun _ : Unit => flatLaw X) (jointPhase fun _ => phase ℓ z)
    (productTest fun _ => f)
  rw [product_payoff, Fintype.prod_unique] at hv
  exact hv.trans hu

end OrderedPhases.Power.Residues
