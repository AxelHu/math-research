import CutOverlaps.PairSwap
import CutOverlaps.DerivativeDrop

/-! The scale of the stopped prefix is exactly the derivative
supremum used by the continuation estimates. The two continuation
words are chosen before either the outer word or the stopped prefix. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line
open TestGeometry Continuations

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {n : ℕ}

def wordScale (f : A → ℝ → ℝ) (P : Word A n) : ℝ :=
  scale f segment (extend P) n

theorem wordScale_block (f : A → ℝ → ℝ) (n : ℕ) (w : Path A) :
    wordScale f (block 0 n w) = scale f segment w n :=
  scale_depends f segment n (read_extend _)

def SwapPair.Separated (q : SwapPair f) : Prop :=
   ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ l : ℕ, ∃ w₀ w₁ : Word A l, ∀ {m n : ℕ} (W : Word A m) (P : Word A n),
      ∃ z₀ z₁ : ℝ, a * wordScale f P ≤ |z₁-z₀| ∧ |z₁-z₀| ≤ b * wordScale f P ∧
        (∀ x ∈ segment,
          |q.signal W (product f P (product f w₀ x)) - z₀| ≤ ξ * wordScale f P) ∧
        (∀ x ∈ segment,
          |q.signal W (product f P (product f w₁ x)) - z₁| ≤ ξ * wordScale f P)

end CutOverlaps.Line
