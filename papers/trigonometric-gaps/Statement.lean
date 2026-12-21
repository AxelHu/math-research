import TrigonometricGaps

/-!
# Reader statements for Preprint 325

The interval length in Dual.M is measured in turns. The spectrum is
the original list of real frequencies. No Laplace representation,
interpolation rule or trigonometric witness is assumed here.
-/

open TrigonometricGaps MeasureTheory Set

section Duality

variable {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i)
include hf

example : IsLeast {d : ℝ | 0 ≤ d ∧ ∃ c, Dual.SupportsDual f c d} (Dual.M f) :=
  Dual.isLeast_probability_lengths hf

example (d : ℝ) (hd : 0 ≤ d) : Dual.Positive f d ↔ d < Dual.M f :=
  Dual.positive_iff_lt_M hf hd

end Duality

section OppositePairs

variable {m : ℕ} [NeZero m] {a : Fin m → ℝ} {L : ℝ}
    (ha : StrictMono a) (hp : ∀ i, 0 < a i) (hle : ∀ i, a i + a i.rev ≤ L)
include ha hp hle

example : (m : ℝ) / L ≤ Dual.M a ∧
    (Dual.M a = (m : ℝ) / L ↔
      (∀ i, a i + a i.rev = L) ∧ SymmetricGrid.Good L a) :=
  Pairs.estimate ha hp hle

variable {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) (hsub : range a ⊆ range f)
include hf hsub

example : (m : ℝ) / L ≤ Dual.M f ∧
    (Dual.M f = (m : ℝ) / L ↔ (∀ i, a i + a i.rev = L) ∧
      SymmetricGrid.Good L a ∧ ∀ j, ∃ i, ∃ k : ℤ, f j = a i + k * L) :=
  Pairs.selection ha hp hle hf hsub

example (he : Dual.M f = (m : ℝ) / L) (c : ℝ) (μ : Measure ℝ) :
    (IsProbabilityMeasure μ ∧
      μ.support ⊆ Icc (c - (m : ℝ) / L / 2) (c + (m : ℝ) / L / 2) ∧
      ∀ j, Dual.fourier μ (f j) = 0) ↔
    μ = SymmetricGrid.atomic L c (SymmetricGrid.weights L a) :=
  Pairs.selection_law ha hp hle hf hsub he c μ

end OppositePairs

example {K : ℕ} {h B : ℝ} {f : Fin (K + 1) → ℝ}
    (hp : ∀ i, 0 < f i) (hh : 0 < h)
    (hg : ∀ i : Fin K, f i.castSucc + h ≤ f i.succ) (hb : f (Fin.last K) ≤ B) :
    ((K : ℝ) + 1) / (2 * B - K * h) ≤ Dual.M f ∧
    (Dual.M f = ((K : ℝ) + 1) / (2 * B - K * h) ↔
      f = Progression.freq K (B - K * h) h ∧ (K = 0 ∨ h ≤ 2 * (B - K * h))) :=
  Progression.separated hp hh hg hb

example {a h : ℝ} (K : ℕ) (ha : 0 < a) (hh : 0 < h) :
    Dual.M (Progression.freq K a h) = 1 / (2 * a) ↔
      K = 0 ∨ ∃ n : ℤ, h = n * (2 * a) :=
  Progression.half_period_iff K ha hh

section Squares

open TrigonometricGaps.Squares

variable {N : ℕ} (hN : 1 ≤ N) (K : ℕ)
include hN

example : ((min K N : ℕ) + 1 : ℝ) / (5 * (N : ℝ)^2) ≤ maxPrefix N K ∧
    maxPrefix N K ≤ Dual.M (spectrum (block N K)) :=
  prefix_max hN K

example : Dual.M (spectrum (block N K)) = maxPrefix N K ↔
    K = 0 ∨ K = 1 ∧ 2 ≤ N :=
  prefix_eq_iff hN K

example : 1 - (K : ℝ) / N ≤
      Dual.M (spectrum (block N K)) / (((K : ℝ) + 1) / (2 * (N : ℝ)^2)) ∧
    Dual.M (spectrum (block N K)) / (((K : ℝ) + 1) / (2 * (N : ℝ)^2)) ≤
      1 - (K : ℝ) / N + 3 * ((K : ℝ) / N)^2 :=
  ratio_bounds hN K

end Squares

example {A : Finset ℕ} {N : ℕ} (ha : A ⊆ Finset.Ioc 0 N) (hne : A.Nonempty) :
    (A.card : ℝ) / (2 * (N : ℝ) - A.card + 1) ≤ Dual.M (spectrum A) ∧
    (Dual.M (spectrum A) = (A.card : ℝ) / (2 * (N : ℝ) - A.card + 1) ↔
      A = Finset.Ioc (N - A.card) N) :=
  TrigonometricGaps.minimum ha hne

section MissingArc

open TrigonometricGaps.Circle

example {τ : Measure UnitAddCircle} [IsProbabilityMeasure τ]
    {N k : ℕ} {c g : ℝ} (hcard : (active τ N).card = k)
    (hg : g ∈ Icc (0 : ℝ) 1) (h : Omits τ c g) :
    g ≤ gap N k ∧ (g = gap N k → active τ N = Finset.Ioc 0 k ∧ τ = gridLaw N k c) :=
  missing_arc hcard hg h

example {N k : ℕ} (hk : k ≤ N) (c : ℝ) :
    ∃! τ : Measure UnitAddCircle, IsProbabilityMeasure τ ∧
      (active τ N).card = k ∧ Omits τ c (gap N k) :=
  unique_gridLaw hk c

end MissingArc

open Matrix

example {ι : Type*} [Fintype ι] [DecidableEq ι] {A D : Matrix ι ι ℝ}
    (x : ι → ℝ) (heven : Even (Fintype.card ι)) (hA : Aᵀ = -A)
    (hD : ∀ i j, D i j = (x j - x i) * A i j)
    (hneg : SkewDistance.NegativeOnZeroSum D) :
    A.det ≠ 0 :=
  SkewDistance.det_ne_zero x heven hA hD hneg
