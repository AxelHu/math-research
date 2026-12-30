module

import PhaseRigidity
import OrderedTranslation
import OrderedGluing
import OrderedFibers
import OrderedTransfer
import OrderedFaces

/-!
# Exact comparison, ordered lifting and correlation bounds

The source uses its connected components as coordinates. The target
need only have injective joint readout. Permutations of the parties
are not allowed. Projective means equality up to a nonzero scalar.
-/

section Exact

open PhaseRigidity PhaseDetection.Tensor

variable {p : ℕ} [Fact p.Prime]
variable {V : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)
variable (M : Sigma J → Y →ₗ[ZMod p] ZMod p)
variable (q : CirclePhase p (∀ v, X v)) (r : CirclePhase p Y)
variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [∀ v, Fintype (J v)] [∀ v, Fintype (X v)] [Fintype Y]
variable (hc : Configuration L) (hm : Function.Injective (fun y j => M j y))

include hc hm

example {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] :
    Projective L M q r I ↔
      ∃ a : Alignment L M, (phaseData L q (a.back r)).Proportional ∧
        (phaseData L q (a.back r)).graph.Balanced ∧
        (Even (Fintype.card I) ∨ (phaseData L q (a.back r)).graph.OddSquare) :=
  projective_iff L M q r hc hm

example :
    (∀ k : ℕ, 0 < k → ¬ Projective L M q r (Fin k)) ∨
    (∀ k : ℕ, 0 < k → (Projective L M q r (Fin k) ↔ Even k)) ∨
    (∀ k : ℕ, 0 < k → Projective L M q r (Fin k)) :=
  projective_trichotomy L M q r hc hm

example (h : ∃ k : ℕ, 0 < k ∧ Projective L M q r (Fin k)) :
    Projective L M q r (Fin 2) ∧
      ∃ a : Alignment L M, expand (auxRead (parties L)) (flagWeight L M q r a) identity ≠ 0 ∧
        FlagConversion L M q r a :=
  (two_copy_criterion L M q r hc hm).2 h

example {I : Type*} [Fintype I] [DecidableEq I] (a : Alignment L M) {d : ℕ}
    {U : V → Matrix I I (ZMod p)} (hn : ¬ Projective L M q r (Fin 2))
    (ha : (phaseData L q (a.back r)).Approx U d) :
    Fintype.card I ≤ 4 * Fintype.card V * d :=
  projective_obstruction L M q r hc hm a hn ha

end Exact

section Ordered

open OrderedPhases

variable {X J D : Type} [Fintype X] [Fintype J] [Fintype D] [DecidableEq X]
  [DecidableEq D] [Nonempty X] [Nonempty J] (L : J → X → D)

example : (∃ d, ∀ q : X → Circle, Tests L q d ↔ Factors L q) ↔
    InjectiveAbelianization L :=
  finite_iff_injective L

example (h : Lifts L) (d : ℕ) :
    (∀ q : X → Circle, Tests L q d ↔ Factors L q) ↔ depth L ≤ d :=
  shortest_criterion L h d

example (hl : Lifts L) {τ : ℝ} (ht : 0 < τ) : Power.Uniform L τ :=
  Power.Fibers.uniform_any hl ht

example : IsGreatest Power.Six.Coefficients 1 := Power.Six.optimal

open Translation

variable [AddGroup X]

example (p : J → ℕ) (hp : ∀ j, (p j).Prime)
    (R : ∀ j, Dual X (p j)) (b : ∀ j, ZMod (p j) → D)
    (hb : ∀ j, Function.Injective (b j)) :
    let M := fun j x => b j (R j x)
    ∀ q : X → Circle, Factors M q ↔ Tests M q (depth M) :=
  mixed_criterion p hp R b hb

example (p : J → ℕ) (hp : ∀ j, (p j).Prime)
    (R : ∀ j, Dual X (p j)) (b : ∀ j, ZMod (p j) → D)
    (hb : ∀ j, Function.Injective (b j))
    {τ : ℝ} (ht : 0 < τ) : Power.Uniform (fun j x => b j (R j x)) τ :=
  Power.Fibers.uniform_any (mixed_lifts p hp R b hb) ht

end Ordered

section Linear

open OrderedPhases

variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq X] [Nonempty J]
  {p : ℕ} [Fact p.Prime] [AddCommGroup X] [Module (ZMod p) X]
  (A : J → X →ₗ[ZMod p] ZMod p)

example : Lifts (readout A) := linear_lifts A

example (d : ℕ) : (∀ q : X → Circle, Tests (readout A) q d ↔ Factors (readout A) q) ↔
    depth (readout A) ≤ d :=
  shortest_criterion _ (linear_lifts A) d

example {τ : ℝ} (ht : 0 < τ) : Power.Uniform (readout A) τ :=
  Power.Fibers.uniform_any (linear_lifts A) ht

end Linear

section Isolation

open OrderedPhases OrderedPhases.Translation
open scoped commutatorElement

variable {X I : Type*} [AddGroup X] [Fintype I] {p : ℕ} [Fact p.Prime]
  {x₀ : X} {x : I → X} {a : Dual X p} {v : I → Dual X p}

example (fr : Frame x₀ x a v) :
    port ⁅universal X p,universal X p⁆ a (excluded p x₀ x) =
      lowerCentralSeries _ (Fintype.card I * (p-1)) ⊓ ⁅N (ZMod p),N (ZMod p)⁆ :=
  frame_derived_port fr

example (fr : Frame x₀ x a v) (hp : 2 < p) (r : ℕ) :
    lowerCentralSeries _ r ⊓ ⁅N (ZMod p),N (ZMod p)⁆ ≤
      port ⁅universal X p,universal X p⁆ a (excluded p x₀ x) ↔
      Fintype.card I * (p-1) ≤ max r 2 :=
  frame_cutoff fr hp r

end Isolation

open OrderedPhases.Power in
example {n : ℕ} [NeZero n] {X J D : Type} [AddCommGroup X] [AddCommGroup D]
    [Fintype X] [Fintype J] (ℓ : X →+ ZMod n) (R : J → X →+ D) (h k : X)
    (hh : ℓ h = 1) (hk : ℓ k = 1) (hs : ∀ j, R j h = 0 ∨ R j k = 0) :
    IsGreatest (Residues.Coefficients ℓ R) (((n:ℝ)^2 - 1) / (24 * (n:ℝ)^2)) :=
  Residues.optimal ℓ R h k hh hk hs

section General

open OrderedPhases OrderedPhases.Power Filter
open scoped Topology

variable {X J D : Type} [Fintype X] [Fintype J] [DecidableEq X]
    [DecidableEq D] (L : J → X → D)

example (hl : Lifts L) {τ : ℝ} (ht : 0 < τ) : Uniform L τ :=
  Fibers.uniform_any hl ht

example (μ : ℕ → Law X) (q : ℕ → X → Circle) (hl : Lifts L)
    {τ : ℝ} (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    Tendsto (Fibers.initial L μ q) atTop (𝓝 0) ↔
      (∃ i, value L (μ i) (q i) = 0) ∨ ¬ Summable (fun i => 1 - value L (μ i) (q i)) :=
  Fibers.series μ q hl ht hm

example [Nonempty X] (hl : Lifts L) : Transfer.Scales L :=
  Transfer.scales_of_lifts L hl

omit [DecidableEq X] [DecidableEq D] in
example [Nonempty X] (ν : Law X) {η : ℝ} (he : 0 < η) (hm : ∀ x, η ≤ ν.mass x) :
    Transfer.Scales L ↔ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Transfer.OnLaw L ν t :=
  Transfer.reference_iff L ν he hm

omit [DecidableEq X] in
example [Nonempty X] [DecidableEq J] [Fintype D]
    {I : Type} [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle)
    {θ τ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1) (hr : Transfer.OnLaw L (Residues.flatLaw X) θ)
    (hτ : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^
      (θ*τ / (Transfer.costFactor L + θ*τ)) :=
  Transfer.flat_uniform L μ q ht hu hr hτ hm

example [Nonempty J] :
    Faces.Unrestricted L ↔ ∀ A : Faces.Face X, Faces.Circuit (relations L) A.val →
      ∃ a ∈ A.val, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Faces.OneRow L A a t :=
  Faces.one_row_criterion L

example [Nonempty J] [Fintype D] (S : Finset (Faces.Face X)) (hc : Faces.Covers L S) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (μ : Law X) (q : X → Circle),
      1 - value L μ q ≤ R * Faces.profile L S μ q :=
  Faces.gaps L S hc

omit [DecidableEq X] in
example [Nonempty J] [Fintype D] (μ : Law X) (q : X → Circle) :
    ∃ u : X → UnitAddCircle, (∀ z ∈ relations L, eval u z = eval (angle ∘ q) z) ∧
      Faces.energy μ u = 2 * (1 - value L μ q) :=
  Faces.energy_min L μ q

end General
