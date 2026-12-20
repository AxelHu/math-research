import FiniteHeightDeficit

/-!
Standalone instances of the main results of the library. The pair
estimate assumes the normalized support bound and integrability, and
works for arbitrary real-valued measurable columns on any measure space.
-/

open FiniteHeightDeficit MeasureTheory

variable {p q s : ℝ}

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V W : Ω → ℝ}
    (hp : 1 < p) (hs : 0 ≤ s)
    (hu : Integrable U μ) (hv : Integrable V μ) (hw : Integrable W μ)
    (hu0 : ∀ w, 0 ≤ U w) (hv0 : ∀ w, 0 ≤ V w)
    (A B : Finset ℝ) (hA : ∀ w, 0 < U w → U w ∈ A)
    (hB : ∀ w, 0 < V w → V w ∈ B)
    (hdom : ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2,
      (∫ w, max (max (x * U w) (y * V w)) (W w) ∂μ) ≤ (x^p + y^p + s)^p⁻¹) :
    (p-1) * ((2:ℝ)^p + 2^p + s)^(p⁻¹-2) / (512 * (1 + (A.card:ℝ)*B.card)^2) ≤
      ∫ x in (1:ℝ)..2, ∫ y in (1:ℝ)..2, (x^p+y^p+s)^p⁻¹ -
        (∫ w, max (max (x * U w) (y * V w)) (W w) ∂μ) :=
  column_loss hp hs hu hv hw hu0 hv0 A B hA hB hdom

example {a b C L : ℝ} {f w : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc a b)) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hl : ∀ x ∈ Set.Icc a b, L ≤ w x) (hl0 : 0 ≤ L) :
    (ConvexOn ℝ (Set.Icc a b) (fun x => f x - C/2*x^2) →
      C*L*(b-a)^3/24 ≤ ∫ x in a..b, f x * w x) ∧
    (ConcaveOn ℝ (Set.Icc a b) (fun x => f x + C/2*x^2) →
      C*L*(b-a)^3/12 ≤ ∫ x in a..b, f x * w x) :=
  ⟨weighted_tangent hab.le hf hw h0 hl hl0,weighted_chord hab hf hw h0 hl hl0⟩

example (hpq : p.HolderConjugate q) :
    StrictMonoOn (profile p q) (Set.Ioi 0) ∧
    StrictConcaveOn ℝ (Set.Ioi 0) (profile p q) ∧
    ∀ x : ℝ, 0 < x →
      profile p q x = (1 - Real.exp (-x))^p / (1 - Real.exp (-(q*x)))^(p-1) :=
  ⟨profile_mono hpq,profile_concave hpq,fun _ hx => profile_formula hpq hx⟩

example {z r : ℝ} {a b : ℕ} (hpq : p.HolderConjugate q) (hz : 0 < z)
    (hr : 1 < r) (hn : z*r^(a*b) ≤ 1) :
    ∃ A B : ℕ → ℝ, (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
    (∀ n < a*b, ∃ i < a, ∃ j < b,
      knot q (nodes z r n) (nodes z r (n+1)) = A i / B j) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y →
      crossingSum q (nodes z r) (a*b) x y ≤ (x^p + y^p)^p⁻¹) :=
  product_envelope hpq hz hr hn

example (r : Fin 6 → ℝ) (hr : Six.inWindows r)
    (A : Fin 2 → ℝ) (B : Fin 3 → ℝ) (ha : ∀ i, 0 < A i) (hb : ∀ j, 0 < B j) :
    ¬ ∀ i, ∃ s t, r i = A s / B t :=
  Six.no_two_by_three r hr A B ha hb
