module
public import PriceTransfer.Pivot

@[expose] public section

/-!
# Certificates for a retained layer

A quotient specifies the common labels and a minimal representative.
A slicing specifies actual additive masks, the characters that they
annihilate, and free-coordinate parametrizations on their fibres.
The two bounds below have explicit constants.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {X W R T G : Type*}
    [AddCommGroup X] [Fintype X] [AddCommGroup W] [Fintype W] [DecidableEq (Dual W)]
    [AddCommGroup R] [Fintype R] [AddCommGroup T] [Fintype T]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {I : Type} [LinearOrder I] [Fintype I]

/-- Common quotient data for a retained layer. Slots outside I are
combined into one unrestricted residual function on each side. -/
structure Code (p : Dual ((I → W) × R) → G) (q : Dual ((I → W) × T) → G) where
  π : (I → Dual W) →+ G
  first : ∀ χ ψ, p (puncturedDual (χ, ψ)) = π χ
  second : ∀ χ ψ, q (puncturedDual (χ, ψ)) = π χ
  rep : G → I → Dual W
  lift : ∀ v, π (rep v) = v
  minimal : ∀ v x, π x = v → weight (rep v) ≤ weight x
  A : Finset I
  B : Finset I
  separate : Disjoint A B
  size_eq : A.card = B.card
  infoA : ∀ v, Information (univ.filter (fun x => π x = v)) A
  infoB : ∀ v, Information (univ.filter (fun x => π x = v)) B

variable {p : Dual ((I → W) × R) → G} {q : Dual ((I → W) × T) → G}

def Code.d (C : Code p q) (v : G) := weight (C.rep v)

def Code.upper (C : Code p q) (ε : ℝ) :=
  C.A.card * (Fintype.card W : ℝ) * (Real.exp 1 * (2 * ε)) ^ 2

theorem Code.estimate (C : Code p q)
    (a b : I → W → ℂ) (r : R → ℂ) (s : T → ℂ)
    (hr : ∀ x, ‖r x‖ ≤ 1) (hs : ∀ x, ‖s x‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : Real.exp 1 * (2 * ε) ≤ 1)
    (ha : ∀ i, Close (a i) ε) (hb : ∀ i, Close (b i) ε) (v : G) :
    Real.exp (C.d v) * affinity p q (fun χ => ‖fourier (punctured a r) χ‖)
      (fun χ => ‖fourier (punctured b s) χ‖) v ≤ Real.exp (C.upper ε) :=
  projected_fourier a b r s hr hs
    (fun i x => ((ha i).unit x).le) (fun i x => ((hb i).unit x).le)
    hε hε' (fun i => (ha i).near) (fun i => (hb i).near) p q C.π C.first C.second
    v (C.d v) (C.minimal v) (C.infoA v) (C.infoB v) C.separate C.size_eq

/-- The deterministic data used to construct the Hilbert boundary
certificate. The parameter K counts omitted slots other than the
randomly exposed set. -/
structure Slicing (C : Code p q) (ρ : Dual X →+ G)
    (a b : I → W → ℂ) (F : X → ℂ) where
  K : ℕ
  Space : (I → Bool) → Type
  [group : ∀ s, AddCommGroup (Space s)]
  [fin : ∀ s, Fintype (Space s)]
  u : ∀ s, Space s →+ X
  kills : ∀ ψ s, (∀ i, C.rep (ρ ψ) i ≠ 0 → s i = true) → ∀ y, ψ (u s y) = 1
  pivot : ∀ s x, Pivot a b s (fun y => F (x + u s y)) K

attribute [instance] Slicing.group Slicing.fin

variable {C : Code p q} {ρ : Dual X →+ G} {a b : I → W → ℂ} {F : X → ℂ}

def Slicing.lower (D : Slicing C ρ a b F) (ε : ℝ) :=
  (D.K * (2 * ε) ^ 2 - costRate * ∑ i, deficit (a i) (b i)) / 2

omit [Fintype X] [Fintype G] in
lemma Slicing.coverage (D : Slicing C ρ a b F) (ψ : Dual X) :
    Real.exp (-C.d (ρ ψ)) ^ 2 ≤ ∑ s, maskMass s * keep (D.u s) ψ :=
  profile_coverage D.u ψ (C.rep (ρ ψ)) (D.kills ψ)

omit [Fintype X] [Fintype G] in
theorem Slicing.estimate (D : Slicing C ρ a b F) {ε : ℝ}
    (ha : ∀ i, Close (a i) ε) (hb : ∀ i, Close (b i) ε)
    (he : 2 * (2 * ε) ≤ 1) (x : X) :
    ∑ s, maskMass s * ‖slice (D.u s) F x‖ ^ 2 ≤ Real.exp (D.lower ε) ^ 2 := by
  rw [lower, Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le]
  exact slice_decay D.u F x (fun i => deficit (a i) (b i))
    (fun i => (deficit_bounds (ha i) (hb i)).1)
    (fun i => (deficit_bounds (ha i) (hb i)).2.1) _ (fun s => (D.pivot s x).estimate ha hb he)

end
end PhasePrices.Transfer
