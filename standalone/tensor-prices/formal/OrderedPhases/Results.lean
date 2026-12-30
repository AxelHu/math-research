module

public import OrderedPhases.Cover
public import OrderedPhases.Iteration
public import OrderedPhases.Perfect
public import OrderedPhases.Relabel

@[expose] public section

/-!
# Ordered phases: main interfaces

The finite-support criterion and sharp depth are unconditional
equivalences. For cyclic alphabets the ambient truncation theorem is
also unconditional, as is lifting under three-set separation. The
general prime-field lifting implication exposes a layer approximation
hypothesis. The analytic upper bound exposes the gluing hypothesis.
No word length bound in terms of the nilpotent cutoff is used.
-/

namespace OrderedPhases

variable {X J D : Type*}

theorem Cover.mono {L : J → X → D} {b : D} {m n : ℕ} (h : Cover L b m)
    (hle : m ≤ n) : Cover L b n := by
  intro j
  obtain ⟨S,T,sets,hl,hh⟩ := h j
  exact ⟨S,T,sets,hl.trans hle,hh⟩

section Finite

variable [Fintype J] [Fintype D] [Fintype X] [DecidableEq D] [DecidableEq X]
  (L : J → X → D)

theorem finite_iff_injective [Nonempty X] [Nonempty J] :
    (∃ d, ∀ q : X → Circle, Tests L q d ↔ Factors L q) ↔ InjectiveAbelianization L :=
  (finite_iff_lifts L).trans (abelianization_iff L).symm

theorem finite_iff_truncated [Nonempty X] [Nonempty J] {b : D} {n : ℕ}
    (hc : Cover L b n) :
    (∃ d, ∀ q : X → Circle, Tests L q d ↔ Factors L q) ↔ Truncated L b n :=
  (finite_iff_lifts L).trans (truncated_iff L b hc).symm

theorem exact_depth (h : Lifts L) :
    (∀ q : X → Circle, Factors L q ↔ Tests L q (depth L)) ∧
    (∀ d, (∀ q : X → Circle, Tests L q d ↔ Factors L q) ↔ depth L ≤ d) ∧
    (relations L ≠ ⊥ → ∃ q : X → Circle, ¬ Factors L q ∧
      (∀ e < depth L, Tests L q e) ∧ ∃ w : Word X, w.length = depth L ∧
        Cancels L w ∧ readWord q w ≠ 1) :=
  ⟨depth_criterion L h,shortest_criterion L h,worst_phase L h⟩

end Finite

section Cyclic

open Translation

variable [Fintype J] [Nonempty J] [Fintype X] [DecidableEq X]
  [AddGroup X] {p : ℕ} [NeZero p] (R : J → X →+ ZMod p)

theorem finite_iff_shallow {n : ℕ} (hc : Cover (inputs R) 0 n) :
    (∃ d, ∀ q : X → Circle, Tests (inputs R) q d ↔ Factors (inputs R) q) ↔
      Shallow R n :=
  (finite_iff_lifts _).trans (shallow_iff_lifts R hc).symm

theorem three_set_criterion (hc : Cover (inputs R) 0 1) :
    ∀ q : X → Circle, Factors (inputs R) q ↔ Tests (inputs R) q (depth (inputs R)) :=
  depth_criterion _ (three_set_lifts R hc)

end Cyclic

section Linear

open Translation

variable [Fintype J] [Nonempty J] [Fintype X] [DecidableEq X]
  {p : ℕ} [Fact p.Prime] [AddCommGroup X] [Module (ZMod p) X]
  (A : J → X →ₗ[ZMod p] ZMod p)

/-- At most four pairwise nonproportional columns require no
homogeneous approximation hypothesis. -/
theorem four_columns (hn : ∀ j, A j ≠ 0)
    (hp : ∀ j k, j ≠ k → ∀ t : ZMod p, t • A k ≠ A j)
    (hm : Fintype.card J ≤ 4) : Lifts (readout A) :=
  three_set_lifts (fun j => (A j).toAddMonoidHom)
    ((linear_cover A hn hp).mono (by omega : Fintype.card J - 3 ≤ 1))

/-- The cutoff in the paper is k = max(2, m-1). The first layer
requiring the remaining approximation input is E₃, indexed by 2. -/
theorem linear_of_layers (hn : ∀ j, A j ≠ 0)
    (hp : ∀ j k, j ≠ k → ∀ t : ZMod p, t • A k ≠ A j)
    (ha : Through X p (Fintype.card J - 3)) : Lifts (readout A) :=
  lifts_of_layers (fun j => (A j).toAddMonoidHom) (linear_cover A hn hp) ha

end Linear

section Power

open Translation Power

variable {Y K : Type} [Fintype K] [Nonempty K] [Fintype Y] [DecidableEq Y]
  [AddGroup Y] {p : ℕ} [NeZero p] (R : K → Y →+ ZMod p)

/-- Shallow solvability and the combinatorial gluing input together
imply the uniform theorem with arbitrary complex tests. -/
theorem power_of_shallow {n : ℕ} (hc : Cover (inputs R) 0 n)
    (hs : Separates (inputs R)) (ha : Shallow R n)
    (hg : Gluing (inputs R)) {τ : ℝ} (ht : 0 < τ) : Uniform (inputs R) τ :=
  uniform _ _ hs ((shallow_iff_lifts R hc).mp ha) hg ht

theorem power_three_sets (hc : Cover (inputs R) 0 1)
    (hs : Separates (inputs R)) (hg : Gluing (inputs R))
    {τ : ℝ} (ht : 0 < τ) : Uniform (inputs R) τ :=
  power_of_shallow R hc hs (shallow_one R) hg ht

end Power

end OrderedPhases
