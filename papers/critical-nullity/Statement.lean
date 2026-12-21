import CriticalNullity

/-! Sample instantiations of the statements from Sections 4 to 6.
The geometric hypotheses used to obtain the kernel and model bounds
are proved in the paper. -/

open CriticalNullity Filter MeasureTheory Finset Metric

example {s q a m b K : ℝ} (ha : 1 ≤ a) (hm : 0 < m) (hb : 0 < b)
    (h : ∀ᶠ R in atTop, m * (b * ∫ x in a..R, (x : ℝ) ^ (s - q - 1)) ≤ K) :
    s < q :=
  strict_rank ha hm hb h

section Grid

variable {ι : Type*} [Fintype ι] {N : ℕ} {K c : ℝ}

example (R : Row ι N K) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    (1 - c * K) * (∑ x, R.weight x * Real.exp (c * ∑ i ∈ range N, R.cost i x)) ≤
      ∑ x, R.weight x :=
  R.exponential hK c hc

example (G : Grid ι N K) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    (1 - c * K) * (∑ x, G.weight x * Real.exp (c *
      ∑ i ∈ range N, G.a i * mass G.weight (fibre univ (G.cell i) x))) ≤
      ∑ x, G.weight x :=
  G.exponential hK c hc

end Grid

section Measures

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {w d : ℕ → ℝ}
  {k : ℕ → C(Y × Y, ℝ)} {M J B C c : ℝ}

example (K : C(Y × Y, ℝ)) : Continuous (average K c) :=
  continuous_average K c

example {o : Y} (A : Anchors μ d w k M o) (hw : ∀ i, 0 ≤ w i)
    (h0 : 0 ≤ B) (hBC : B < C)
    (hlim : ∀ z, Arrives A.models z → 0 < z.1 →
      ∀ L, potential (partialKernel k L) z o ≤ B)
    {ξ : Measure X} {x : X} {b : ℝ} (hb : 0 ≤ b)
    (hd : ∀ᶠ n in atTop, ξ.real (closedBall x (d n)) ≤ b * μ.real (closedBall x (d n))) :
    ∀ L, ∀ᶠ n in atTop,
      ∑ i ∈ range L, w (n+i) * ξ.real (closedBall x (d (n+i))) ≤ b * C :=
  A.comparison hw h0 hBC hlim hb hd

example [SecondCountableTopology X]
    (T : Atlas μ d w k M J) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c)
    (hlim : ∀ z, Arrives T.models z → 0 < z.1 →
      ∀ L, average (partialKernel k L) c z ≤ B)
    (h1 : 1 ≤ B) (hBC : B < C)
    {N : ℕ → ℕ} (P : ∀ i, Cover X (d i) (N i)) (hN : ∀ i, 0 < N i) (L : ℕ) :
    limsup (fun n => ∑ i ∈ range L, w (n+i) / N (n+i)) atTop ≤ (J * C - 1) / c :=
  (T.obstruction hw hc hlim h1 hBC P hN).limsup
    (fun i => div_nonneg (hw i) (Nat.cast_nonneg (N i))) L

end Measures

example {a : ℕ → ℝ} {K ε b : ℝ} (h : LateBound a K) (ha : ∀ i, 0 ≤ a i)
    (he : 0 < ε) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      (((range m).filter fun i => b ≤ a (n + i)).card : ℝ) ≤ ε * m :=
  h.sparse ha he hb

example {a : ℕ → ℝ} {K c : ℝ} (h : LateBound a K) (hc : 0 < c)
    (rep : ∀ L : ℕ, ∃ᶠ n : ℕ in atTop, ∀ i < L, c * (↑(i + 1) : ℝ)⁻¹ ≤ a (n + i)) :
    False :=
  h.harmonic_obstruction hc rep
