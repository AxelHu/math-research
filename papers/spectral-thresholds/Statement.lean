import SpectralThresholds

/-! Independent type checks for the principal formal statements of preprint 238. -/

noncomputable section
open SpectralThresholds MeasureTheory Filter Function Finset
open scoped Topology

section Circle
variable {μ : Measure (AddCircle (1:ℝ))} [IsProbabilityMeasure μ] {b : ℕ}

/-- The exact infimum over finite sums. No choice of a minimizer is assumed. -/
example (hb : 2 ≤ b) (h : MeasurePreserving (fun x : Torus => b • x) μ μ)
    {s : ℕ → ℝ} (hs : Summable s)
    (he : ∀ m, 0 < m → sInf {r : ℝ | ∃ F : Packet μ (times b),
      F.freq.card ≤ m ∧
      (∫ x, ‖(AddCircle.toCircle x : ℂ) - ∑ c ∈ F.freq, F.part c x‖^2 ∂μ) = r} ≤ s m) :
    ∀ᵐ x ∂μ, μ {x} ≠ 0 ∧ (∃ q : ℚ, ((q:ℝ) : Torus) = x) ∧
      ∃ n : ℕ, 0 < n ∧ (fun y : Torus => b • y)^[n] x = x := by
  apply summable_atoms hb h hs
  intro m hm
  simpa only [bestSq, achieved, squaredError, first, Packet.value,
    Finset.sum_apply, Pi.sub_apply] using he m hm

/-- The alternative to full mass on a uniform cycle is a lower bound
at infinitely many dyadic ranks. -/
example (hb : 2 ≤ b) (h : Ergodic (fun x : Torus => b • x) μ) :
    (∃ (x : Torus) (n : ℕ), 0 < n ∧ (times b)^[n] x = x ∧ μ {x} ≠ 0 ∧
       (∀ j < n, μ {(times b)^[j] x} = μ {x}) ∧
       (∀ᵐ y ∂μ, ∃ j < n, (times b)^[j] x = y)) ∨
    ∃ᶠ j : ℕ in atTop,
      1 ≤ 8 * (b:ℝ)^2 * (2:ℝ)^j * bestSq μ (times b) first (2^j) := by
  rcases ergodic_dyadic_gap hb h with hc|hr
  · exact Or.inl hc
  right
  apply hr.mono
  intro j hj
  linarith only [hj]

end Circle

/-- The forecast depends on the input g. The quantifier over the true
orbit comes after the forecast. -/
example {A I : Type*} [Fintype A] [Nonempty A] [Fintype I] {b P : ℕ}
    {T : A → A} {τ : Equiv.Perm I} {e : A → ℂ} (g : I → ℂ)
    (hb : 2 ≤ b) (hP : 0 < P) (hT : ∀ x, T^[P] x = x)
    (hτ : ∀ t, (⇑τ)^[P] t = t) (hu : ∀ x, ‖e x‖ = 1)
    (he : ∀ x, e (T x) = e x ^ b) :
    ∃ y : I → A, ∀ u : I → A, (∀ t, u (τ t) = T (u t)) →
      ∑ t, ‖e (u t)-e (y t)‖ ≤ 2 * (b:ℝ) * ∑ t, ‖e (u t)-g t‖^2 :=
  finite_prediction g hb hP hT hτ hu he

/-- Conditional on public times, the encoder may use any private randomization. -/
example {A M : Type*} [Fintype A] [Fintype M] [DecidableEq A]
    (p : A → ℝ) (q : M → ℝ) (w : M → A → ℝ) (D : M → A)
    (hp : ∀ x, 0 < p x) (hp' : ∀ x, p x ≤ 1) (hq : ∀ m, 0 < q m)
    (hq' : ∑ m, q m = 1) (hw : ∀ m x, 0 ≤ w m x) (hx : ∀ x, ∑ m, w m x = p x)
    {β I : ℝ} (hb : 0 < β) (hI : ∀ x, -Real.log (p x) ≤ I) :
    (∑ m, ∑ x, w m x * (max (-Real.log (p x) - -Real.log (q m)) 0) ^ β) ≤
      β ^ β * Real.exp (-β) + (∑ m, ∑ x, if x = D m then 0 else w m x) * I ^ β :=
  decoding_moment p q w D hp hp' hq hq' hw hx hb hI

/-- Deterministic part of the nonatomic construction. The hypothesis on ε
is the dyadic error estimate from the paper. -/
example {s : ℕ → ℝ} (hs : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → s n ≤ s m)
    (hn : ∀ n, 0 ≤ s n) (h0 : Tendsto s atTop (𝓝 0)) (h : ¬ Summable s)
    {C : ℝ} (hC : 0 < C) :
    ∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ 1/2) ∧ (¬ Summable p) ∧
      ∀ ε : ℕ → ℝ, DecreasingFromOne ε → (∀ m, 0 ≤ ε m) →
        (∀ j : ℕ, ε (2^j) ≤ ∑' i : ℕ, C / (2:ℝ)^(i+(j+1)) * p (i+(j+1))) →
        (∀ m, 0 < m → ε m ≤ s m) ∧
        ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ε m ≤ δ * s m :=
  bernoulli_parameters hs hn h0 h hC
