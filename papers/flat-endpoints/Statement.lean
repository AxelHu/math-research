import FlatEndpoints

/-! Reader entry points. The two arguments are independent.
The first assumes a compact null support and vanishing nonzero integer
samples of the convolution. The second assumes the per-residue bounds
and takes the continuous-test limit of the finite output codes. -/

open FlatEndpoints Filter MeasureTheory Topology Finset

example (μ β : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure β]
    {K : Set ℝ} (hK : IsCompact K) (hv : volume K = 0) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (hh : ∀ n : ℕ, 0 < n →
      ∫ p, Complex.exp (frequency (p.1 + p.2) * n) ∂μ.prod β = 0)
    {q : ℕ} (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * N ≤ (zeroCount (fun n ↦ transform β (↑(q * n))) N : ℝ) :=
  progression μ β hK hv hs hh hq

example {A : Type} [Fintype A] {R g d : ℕ} (b : A → ℕ)
    (S : Finset (Fin g)) (T : Finset (Fin d))
    (h : ∀ r : ℕ, Fintype.card {a : A // b a % R = r} ≤ 2 ^ Tᶜ.card) :
    ∃ v : A → Fields.Bits Tᶜ,
      Radix.Faithful (R * 2 ^ g * 2 ^ d) (Codes.corrected (S := S) b v) ∧
      ∀ z : Codes.Row A S T, Codes.raw b z ≤ Codes.corrected b v z ∧
        Codes.corrected b v z < Codes.raw b z + 2 ^ d :=
  Codes.assign b S T h

example (b : ℕ → Block) (hb : ∀ i, 2 ≤ (b i).base)
    {C L : ℝ} (hc : 0 < C)
    (hmass : ∀ n, (∏ i ∈ range n, ((b i).base : ℝ)) ≤
      C * ∏ i ∈ range n, ((b i).count : ℝ))
    {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    (hlimit : Tendsto (fun n ↦ Radix.test (Block.truncateAt b n).base
      (Block.truncateAt b n).digit f) atTop (𝓝 L)) :
    L ≤ C * ∫ x in (0 : ℝ)..1, f x :=
  Block.limit b hb hc hmass hf hpos hlimit
