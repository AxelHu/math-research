module

public import OrderedTransfer.Weighted
public import OrderedGluing.CyclicSharp

@[expose] public section

/-!
# A power bound at one law suffices

Test a fixed full-support law once, with arbitrary phases and block
lengths. The resulting estimates allow a different atom floor at
each coordinate. No positive common lower bound is assumed.
-/

noncomputable section
namespace OrderedPhases.Power.Transfer

open Residues Fibers

variable {X J D I : Type} [Fintype X] [Fintype J] (L : J → X → D)

def Scales : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle)
      (τ : I → ℝ), (∀ i, 0 ≤ τ i) → (∀ i x, τ i ≤ (μ i).mass x) →
      (∏ i, value L (μ i) (q i)) ≤ joint L μ q ∧
      joint L μ q ≤ ∏ i, value L (μ i) (q i) ^ (c * τ i)

section Fixed

variable [Nonempty X] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle) (τ : I → ℝ)
  {θ : ℝ}

theorem flat_weighted (ht : 0 < θ) (hu : θ ≤ 1) (href : OnLaw L (flatLaw X) θ)
    (h₀ : ∀ i, 0 ≤ τ i) (h : ∀ i x, τ i ≤ (μ i).mass x)
    {r : ℝ} (hr : 0 < r) (hw : ∀ i, τ i ≤ r) :
    joint L μ q ≤ ∏ i, value L (μ i) (q i) ^ ((θ * τ i) / (costFactor L + θ*r)) := by
  let N : ℝ := Fintype.card X
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let a := fun i => N * τ i
  let b := fun _ : I => 1 / N
  have he (i : I) : a i * b i = τ i := by
    unfold a b
    field_simp
  have h₁ (i : I) (x : X) : a i * (flatLaw X).mass x ≤ (μ i).mass x :=
    (he i).trans_le (h i x)
  have h₂ (i : I) (x : X) : b i * (μ i).mass x ≤ (flatLaw X).mass x :=
    mul_le_of_le_one_right (by unfold b; positivity) (mass_le _ _)
  simpa only [he] using weighted L (flatLaw X) q μ a b ht hu href
    (fun i => mul_nonneg hn.le (h₀ i)) (fun _ => by unfold b; positivity)
    h₁ h₂ hr (fun i => (he i).trans_le (hw i))

theorem flat_uniform (ht : 0 < θ) (hu : θ ≤ 1) (href : OnLaw L (flatLaw X) θ)
    {s : ℝ} (hs : 0 < s) (h : ∀ i x, s ≤ (μ i).mass x) :
    joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^ ((θ*s) / (costFactor L + θ*s)) := by
  rw [rpow_product _ _ _ (fun _ => value_nonneg _ _ _)]
  exact flat_weighted L μ q (fun _ => s) ht hu href (fun _ => hs.le) h hs (fun _ => le_rfl)

theorem finite_scales (ht : 0 < θ) (hu : θ ≤ 1) (href : OnLaw L (flatLaw X) θ) :
    Scales L := by
  have hd := add_pos_of_nonneg_of_pos (costFactor_nonneg L) ht
  refine ⟨θ / (costFactor L + θ), div_pos ht hd,
    (div_le_one hd).mpr (le_add_of_nonneg_left (costFactor_nonneg L)), ?_⟩
  intro I _ _ μ q τ h₀ h
  obtain ⟨x⟩ := ‹Nonempty X›
  have he := flat_weighted L μ q τ ht hu href h₀ h zero_lt_one
    (fun i => (h i x).trans (mass_le _ _))
  exact ⟨lower _ _ _, by simpa only [mul_one, div_mul_eq_mul_div] using he⟩

end Fixed

end OrderedPhases.Power.Transfer
