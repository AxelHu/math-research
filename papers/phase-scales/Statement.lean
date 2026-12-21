import PhaseScales

/-!
# Three scales for permutation moments of quadratic phase states

These statements specialize the detection order, the two comparison
orders and the separating sequence to the seven displayed readouts.
The finite enumeration and the distribution theorem are separate.
-/

open PhaseDetection PhaseDetection.Glue PhaseDetection.MDS
open PhaseScales PhaseScales.Seven Filter Topology

noncomputable section ParametersOfTheState

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {ψ : AddChar (ZMod p) ℂ}

example (hp : 5 < p) (hψ : ψ.IsPrimitive) (Q : QuadraticForm (ZMod p) (Cubic p)) :
    Hidden (readout p) Q ∧
    (Local.Products (readout p) (ψ ∘ Q) ↔ Q ∈ squareSpace (readout p)) ∧
    (¬ Local.Products (readout p) (ψ ∘ Q) → detects Q ψ 3 ∧ firstDetection Q ψ = 3) :=
  detection_result hp hψ Q

example (hp : 5 < p) :
    (Fin 3 → ZMod p) ≃ₗ[ZMod p] (QuadraticForm (ZMod p) (Cubic p) ⧸ squareSpace (readout p)) :=
  middleEquiv hp

example (hp : 5 < p) (ht : t ^ 2 = 2) (a b : ZMod p) :
    a • twist t + b • twist (-t) ∈ squareSpace (readout p) ↔ a = 0 ∧ b = 0 :=
  pair_independent hp ht a b

example (hp : p % 8 = 1) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    detectionOrder (readout p) = 3 ∧
    3 ≤ complexOrder t ψ ∧ complexOrder t ψ ≤ absoluteOrder t ψ ∧
    Nat.log 2 (normRadius p) + 1 ≤ 96 * complexOrder t ψ ∧
    complexOrder t ψ ≤ 38 * (Nat.log 2 (normRadius p) + 1) ∧
    Nat.log 2 (splitPrime p) + 1 ≤ 288 * complexOrder t ψ ∧
    complexOrder t ψ ≤ 76 * Nat.log 2 (splitPrime p) ∧
    Nat.log 2 p + 1 ≤ 192 * absoluteOrder t ψ ∧
    absoluteOrder t ψ ≤ 11 * Nat.log 2 p :=
  three_scales hp ht hψ

example (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    (normRadius p ≤ 40 ^ (16 * complexOrder t ψ) ∧
      complexOrder t ψ ≤ 14 + 24 * Nat.log 2 (normRadius p + 1)) ∧
    (p ≤ 40 ^ (32 * absoluteOrder t ψ) ∧
      absoluteOrder t ψ ≤ 8 + 3 * Nat.log 2 ((p - 1) / 2)) :=
  ⟨complex_bounds hp ht hψ, absolute_bounds hp ht hψ⟩

example (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive)
    (D : Type*) [Fintype D] [Nonempty D] :
    ¬ Tensor.Grouped D (readout p) ψ (twist t) (twist (-t)) :=
  not_grouped hp ht hψ D

example (hp : p % 4 = 1) {d : ℕ} (hd : Odd d) :
    powerOrder t ψ d = complexOrder t ψ :=
  odd_power_order hp hd

example (hp : p % 4 = 1) {d : ℕ} (hd : Even d) (hn : d ≠ 0) :
    powerOrder t ψ d = absoluteOrder t ψ :=
  even_power_order hp hd hn

end ParametersOfTheState

example (B R N : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), N < p ∧ p % 8 = 1 ∧
      ∀ (t : ZMod p) (ψ : AddChar (ZMod p) ℂ), t ^ 2 = 2 → ψ.IsPrimitive →
        B < complexOrder t ψ ∧ R * complexOrder t ψ < absoluteOrder t ψ :=
  separated B R N

example :
    ∃ s : ℕ → Parameters,
      Tendsto (fun n => (s n).prime) atTop atTop ∧
      Tendsto (fun n => (s n).complex) atTop atTop ∧
      Tendsto (fun n => (s n).absolute) atTop atTop ∧
      Tendsto (fun n => ((s n).complex : ℝ) / (s n).absolute) atTop (𝓝 0) :=
  separated_sequence
