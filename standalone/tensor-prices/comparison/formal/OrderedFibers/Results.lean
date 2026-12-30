module

public import OrderedFibers.Alphabet

@[expose] public section

/-!
# Main interfaces without a separation hypothesis

Compression also gives a zero criterion independently of the
existence of ordered lifts. A single zero coordinate annihilates
the entire joint value.
-/

noncomputable section
namespace OrderedPhases.Power.Fibers

section Zero

variable {X J D I : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype D]
  [DecidableEq D] [Fintype I] [DecidableEq I] (L : J → X → D)

theorem mass_zero (μ : Law X) (q : X → Circle) :
    mass L μ q = 0 ↔ value L μ q = 0 := by
  constructor
  · intro he
    exact le_antisymm ((value_le_mass L μ q).trans_eq he) (value_nonneg _ _ _)
  intro he
  have h := card_bound L μ q
  rw [he, mul_zero] at h
  exact le_antisymm h (nonneg _ _ _)

omit [DecidableEq J] [Fintype D] [DecidableEq D] in
theorem joint_zero [Finite D] (μ : I → Law X) (q : I → X → Circle) :
    joint L μ q = 0 ↔ ∃ i, value L (μ i) (q i) = 0 := by
  classical
  let := Fintype.ofFinite D
  constructor
  · intro he
    by_contra! hn
    have hp := Finset.prod_pos (s := Finset.univ)
      (fun i _ => lt_of_le_of_ne (value_nonneg _ _ _) (hn i).symm)
    exact hp.not_ge ((lower L μ q).trans_eq he)
  rintro ⟨i, hi⟩
  have hm := (mass_zero L (μ i) (q i)).mpr hi
  have hu := joint_upper L μ q
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hm] at hu
  exact le_antisymm hu (value_nonneg _ _ _)

end Zero

section General

variable {X J D : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq D]
  {L : J → X → D}

theorem uniform_of_finite [Fintype D]
    (hf : ∃ d, ∀ q : X → Circle, Tests L q d ↔ Factors L q)
    {τ : ℝ} (ht : 0 < τ) : Uniform L τ :=
  uniform_any ((finite_iff_lifts L).mp hf) ht

theorem uniform_of_truncated [Fintype D] [Nonempty J] [Nonempty X]
    {b : D} {n : ℕ} (hc : Cover L b n) (h : Truncated L b n)
    {τ : ℝ} (ht : 0 < τ) : Uniform L τ :=
  uniform_of_finite ((finite_iff_truncated L hc).mpr h) ht

theorem repetition [Nonempty J] [Finite D] (hl : Lifts L)
    (μ : Law X) (q : X → Circle) {τ : ℝ} (ht : 0 < τ)
    (hm : ∀ x, τ ≤ μ.mass x) (hn : ¬ Factors L q) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ n : ℕ,
      joint L (fun _ : Fin n => μ) (fun _ => q) ≤ b ^ n :=
  decay μ L q (uniform_any hl ht) ht hm hn

end General

section Cyclic

open Translation

variable {X J : Type} [Fintype J] [Nonempty J] [Fintype X] [DecidableEq X]
  [AddGroup X] {p : ℕ} [NeZero p] (R : J → X →+ ZMod p)

theorem uniform_of_shallow {n : ℕ} (hc : Cover (inputs R) 0 n)
    (ha : Shallow R n) {τ : ℝ} (ht : 0 < τ) : Uniform (inputs R) τ :=
  uniform_any ((shallow_iff_lifts R hc).mp ha) ht

theorem uniform_three_sets (hc : Cover (inputs R) 0 1) {τ : ℝ} (ht : 0 < τ) :
    Uniform (inputs R) τ :=
  uniform_any (three_set_lifts R hc) ht

end Cyclic

section Linear

open Translation

variable {X J : Type} [Fintype J] [Nonempty J] [Fintype X] [DecidableEq X]
  {p : ℕ} [Fact p.Prime] [AddCommGroup X] [Module (ZMod p) X]
  (A : J → X →ₗ[ZMod p] ZMod p)

theorem uniform_four_columns (hn : ∀ j, A j ≠ 0)
    (hp : ∀ j k, j ≠ k → ∀ t : ZMod p, t • A k ≠ A j)
    (hm : Fintype.card J ≤ 4) {τ : ℝ} (ht : 0 < τ) : Uniform (readout A) τ :=
  uniform_any (four_columns A hn hp hm) ht

theorem uniform_of_layers (hn : ∀ j, A j ≠ 0)
    (hp : ∀ j k, j ≠ k → ∀ t : ZMod p, t • A k ≠ A j)
    (ha : Through X p (Fintype.card J - 3))
    {τ : ℝ} (ht : 0 < τ) : Uniform (readout A) τ :=
  uniform_any (linear_of_layers A hn hp ha) ht

end Linear

end OrderedPhases.Power.Fibers
