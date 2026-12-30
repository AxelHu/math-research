module

public import OrderedPhases.Results
public import OrderedGluing.Sharp

@[expose] public section

/-!
# Public consequences

Every reference to the gluing hypothesis in the original interfaces
can be discharged by Power.gluing. The layer hypothesis used for
arbitrary prime-field readouts is logically separate.
-/

noncomputable section
namespace OrderedPhases.Power

section General

variable {X J D : Type} [Fintype J] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] [Nonempty X] {L : J → X → D}

omit [Nonempty J] in
theorem uniform_of_finite (hs : Separates L)
    (hf : ∃ d, ∀ q : X → Circle, Tests L q d ↔ Factors L q)
    {τ : ℝ} (ht : 0 < τ) : Uniform L τ :=
  uniform_of_lifts L hs ((finite_iff_lifts L).mp hf) ht

theorem uniform_of_truncated {b : D} {n : ℕ} (hc : Cover L b n)
    (hs : Separates L) (h : Truncated L b n) {τ : ℝ} (ht : 0 < τ) : Uniform L τ :=
  uniform_of_finite hs ((finite_iff_truncated L hc).mpr h) ht

end General

section Cyclic

open Translation

variable {X J : Type} [Fintype J] [Nonempty J] [Fintype X] [DecidableEq X]
  [AddGroup X] {p : ℕ} [NeZero p] (R : J → X →+ ZMod p)

theorem uniform_of_shallow {n : ℕ} (hc : Cover (inputs R) 0 n)
    (hs : Separates (inputs R)) (ha : Shallow R n)
    {τ : ℝ} (ht : 0 < τ) : Uniform (inputs R) τ :=
  power_of_shallow R hc hs ha (gluing _) ht

theorem uniform_three_sets (hc : Cover (inputs R) 0 1) (hs : Separates (inputs R))
    {τ : ℝ} (ht : 0 < τ) : Uniform (inputs R) τ :=
  power_three_sets R hc hs (gluing _) ht

end Cyclic

section Linear

open Translation

variable {X J : Type} [Fintype J] [Nonempty J] [Fintype X] [DecidableEq X]
  {p : ℕ} [Fact p.Prime] [AddCommGroup X] [Module (ZMod p) X]
  (A : J → X →ₗ[ZMod p] ZMod p)

theorem uniform_four_columns (hn : ∀ j, A j ≠ 0)
    (hp : ∀ j k, j ≠ k → ∀ t : ZMod p, t • A k ≠ A j)
    (hm : Fintype.card J ≤ 4) (hs : Separates (readout A))
    {τ : ℝ} (ht : 0 < τ) : Uniform (readout A) τ :=
  uniform_of_lifts _ hs (four_columns A hn hp hm) ht

theorem uniform_of_layers (hn : ∀ j, A j ≠ 0)
    (hp : ∀ j k, j ≠ k → ∀ t : ZMod p, t • A k ≠ A j)
    (ha : Through X p (Fintype.card J - 3)) (hs : Separates (readout A))
    {τ : ℝ} (ht : 0 < τ) : Uniform (readout A) τ :=
  uniform_of_lifts _ hs (linear_of_layers A hn hp ha) ht

end Linear

namespace Six

/-- The same coefficient must work for every product instance. -/
def Coefficients : Set ℝ :=
  {c | ∀ (I : Type) [Fintype I] [DecidableEq I] (μ : I → Law X) (z : I → Circle)
    (τ : ℝ), 0 < τ → (∀ i x, τ ≤ (μ i).mass x) →
      joint readout μ (fun i => phase (z i)) ≤
        Real.exp (-(c*τ) * ∑ i, chord (z i ^ 3)^2)}

theorem optimal : IsGreatest Coefficients 1 := by
  constructor
  · intro I _ _ μ z τ ht hm
    simpa only [one_mul] using linear_decay μ z ht hm
  intro c hc
  apply sharp
  intro z
  have hl := lower readout (fun _ : Unit => flatLaw) (fun _ => phase z)
  have hu := hc Unit (fun _ => flatLaw) (fun _ => z) (1/27) (by norm_num)
    (fun _ _ => le_rfl)
  simpa [div_eq_mul_inv] using hl.trans hu

end Six

end OrderedPhases.Power
