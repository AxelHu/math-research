import SmoothDissonance

/-! Read the estimates independently of the internal implementation.
The last example checks actual absolute continuity of a measure under
the stated weak reconstruction and window hypotheses. -/

open SmoothDissonance Filter Topology MeasureTheory Finset

section Blocks

example {a b C : ℝ} (hab : a < b) (hC : 1 ≤ C)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ M : ℕ in atTop, 0 < M ∧ 1 + A/M ≤ 2 ∧
      ∀ (J : Type) [Fintype J] (m : J → ℝ) (bad : Finset J),
        (∀ i, 0 ≤ m i) → (∑ i, m i = 1) →
        (∑ i ∈ bad, m i ≤ ε M) → (∀ i, i ∉ bad → m i ≤ Real.exp (-b * M)) →
        C * (∑ i, m i ^ (1 + A/(M:ℝ))) ≤ Real.exp (-a*A) :=
  InitialBlock.uniform_choice hab hC he

example (I : ℕ → ℝ) (hI : Monotone I) (a loss : ℝ) (ha : 0 ≤ a)
    (good : ℕ → Prop) [DecidablePred good] {b k n : ℕ} (hb : b ≤ k) (hk : k < n)
    (hstep : ∀ i, k < i → i ≤ n → good i → ∃ j < i, b ≤ j ∧
      a * ((i:ℝ)-j) ≤ I i - I j)
    (hcost : ∀ j, b ≤ j → j ≤ k →
      Windows.bill (fun i => if good i then 0 else a) n -
        Windows.bill (fun i => if good i then 0 else a) j ≤ loss * ((n:ℝ)-j)) :
    ∃ j, b ≤ j ∧ j ≤ k ∧ (a-loss) * ((n:ℝ)-j) ≤ I n - I j :=
  Windows.sparse I hI a loss ha good hb hk hstep hcost

end Blocks

section Spectral

variable {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]

example (M : ℕ) (w : ℕ → B → ℝ) (cell : ℕ → B → I)
    (energy : ℕ → B → ℝ) (peak centre : I → ℝ)
    {d e L H : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (he : 0 ≤ e) (hL : 0 ≤ L)
    (hw : ∀ m < M, ∀ b, 0 ≤ w m b)
    (hpeak : ∀ m < M, ∀ b, 0 < w m b → energy m b ≤ peak (cell m b))
    (h0 : ∀ i, 0 ≤ peak i) (hgrid : ∑ i, peak i ≤ H)
    (hlocal : ∀ i m, m < M → Frequency.fibreMass (w m) (cell m) i ≤
      L * (d * Real.exp (-((centre i + m*d)^2)) + e)) :
    ∑ m ∈ range M, ∑ b, w m b * energy m b ≤ L * (8 + M*e) * H :=
  Frequency.stopped_energy M w cell energy peak centre hd hd' he hL hw hpeak h0 hgrid hlocal

end Spectral

section Matrices

variable {V D : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

example (U : Submodule ℝ V) (e : D →ₗ[ℝ] ℝ) (he : Function.Surjective e) :
    Module.finrank ℝ U + Module.finrank ℝ (LinearMap.ker (Parameters.observe U e)) =
      Module.finrank ℝ V * Module.finrank ℝ D :=
  Parameters.dimension U e he

end Matrices

section Output

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]

example (f : ℕ → X → ℝ) (hf : ∀ n, Integrable (f n) ν)
    (hweak : ∀ φ : X → ℝ, Continuous φ → (∀ x, ‖φ x‖ ≤ 1) →
      Tendsto (fun n => ∑ i ∈ range n, ∫ x, φ x * f i x ∂ν)
        atTop (𝓝 (∫ x, φ x ∂μ)))
    (E : ℕ → ℝ) (J : ℕ → Finset ℕ) (L : ℕ → ℕ)
    {C r : ℝ} (k : ℕ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (hE : ∀ n, 0 ≤ E n) (henv : ∀ n : ℕ, E n ≤ C * ((n : ℝ)+1)^k * r^n)
    (hband : ∀ᶠ n in atTop, (∫ x, ‖f n x‖ ∂ν) ≤ ∑ j ∈ J n, E (L n+j))
    (hL : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, 2 * Real.log n ≤ δ * L n) :
    μ ≪ ν :=
  Reconstruction.variable_windows f hf hweak E J L k hC hr hr' hE henv hband hL

end Output

#check Mixture.submultiplicative
#check InitialBlock.iterate
#check Removal.all_scales
#check Frequency.shell_bound
#check Bands.pair
#check Bands.sum_pairs
#check Joint.schur
#check Joint.averaged
#check Joint.witnesses
#check Joint.product
#check NormalRanks.finrank_le_one_of_odd
