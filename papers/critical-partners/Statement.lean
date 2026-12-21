import CriticalPartners

/-! Preprint 296. These statements isolate the finite combinatorics, the
all-window limit, and measure-theoretic consequences. The first law's
moment and Fourier estimates are separate inputs to the paper. -/

noncomputable section

open CriticalPartners Filter Real Finset MeasureTheory
open scoped Topology

namespace CriticalPartnerStatements

variable {g : ℕ → ℝ} {D : ℕ} {t τ c : ℝ}

/-- Endpoint included. The loss is in bits per level. -/
example (ht : 0 < t) (hc : log 2 ≤ 2 * c ^ 2) {u : ℝ}
    (hd : |c * u / √t| < 2⁻¹) :
    (t + u ^ 2) * (binEntropy (2⁻¹ + c * u / √t) / log 2) - t ≤ -(u ^ 4) / t :=
  endpoint_loss ht hc hd

/-- Every finite order, including an identically zero test. -/
example (hg : SourceBudget g) (ht : 0 ≤ t) (ht' : t < D)
    {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹) (hτ : |τ| = 1) :
    ∃ s : ℝ, |s| = 1 ∧ GermSide (fun u => excess t u (q u)) τ s ∧
      ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, costs D g δ M n ∧
        ∀ j : ℕ, j ≤ n → δ * n ≤ ((n - j : ℕ) : ℝ) →
          Certificate (array (rate D t τ (ratio g)) (probability q (ratio g)) j n) s
            ((n - j : ℕ) * t) (deviation δ (ratio g) n) ((n : ℝ) * D) := by
  obtain ⟨s, hs, h⟩ := analytic_side (analytic_excess t hq hq₀) hτ
  exact ⟨s, hs, h, all_windows hg ht ht' hq hq₀ hτ hs h⟩

/-- In every sufficiently long relative window, heavy descendants are
removed at exponentially small cost even on an arbitrary submass. -/
example (hg : SourceBudget g) (ht : 0 < t) (ht' : t < D) (hτ : |τ| = 1)
    (hc : 2 * c ^ 2 < log 2) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, costs D g δ M n ∧
      ∀ j : ℕ, j ≤ n → δ * n ≤ ((n - j : ℕ) : ℝ) →
      let p := array (rate D t τ (ratio g)) (probability (linear t c) (ratio g)) j n
      let a := deviation δ (ratio g) n
      let r := ((n - j : ℕ) : ℝ) * t + a
      ∀ (m : ℝ) (η : (BitIndices (rate D t τ (ratio g)) j n → Bool) → ℝ),
        0 ≤ m → (∀ x, η x ≤ m * mass p x) →
        (∑ x with information p x ≤ r, η x ≤
          m * exp (-(a ^ 2) / (16 * ((n : ℝ) * D)))) ∧
        ∀ (S : Finset (BitIndices (rate D t τ (ratio g)) j n → Bool)) (B : ℝ),
          S ⊆ univ.filter (fun x => r < information p x) → (S.card : ℝ) ≤ B →
          ∑ x ∈ S, η x ≤ B * (m * (2 : ℝ) ^ (-r)) := by
  have hs : biasSign c = 1 := if_pos hc
  filter_upwards [linear_windows hg ht ht' hτ c δ hδ M] with n hn
  refine ⟨hn.1, fun j hj hgap => ?_⟩
  exact (hn.2 j hj hgap).1 hs

/-- The other side has a sparse high-mass prefix cover. -/
example (hg : SourceBudget g) (ht : 0 < t) (ht' : t < D) (hτ : |τ| = 1)
    (hc : log 2 ≤ 2 * c ^ 2) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, costs D g 1 M n ∧
      let p := prefixBias D t τ g (linear t c) n
      let a := deviation 1 (ratio g) n
      let r := (n : ℝ) * t - a
      ((heavy p r).card : ℝ) ≤ (2 : ℝ) ^ r ∧
      1 - exp (-(a ^ 2) / (16 * ((n : ℝ) * D))) ≤ ∑ x ∈ heavy p r, mass p x := by
  have hs : biasSign c = -1 := if_neg (not_lt.mpr hc)
  filter_upwards [linear_windows hg ht ht' hτ c 1 zero_lt_one M] with n hn
  have h := (hn.2 0 (Nat.zero_le n) (by simp)).2 hs
  rw [Nat.sub_zero] at h
  exact ⟨hn.1, h⟩

/-- Measure singularity from the first-factor per-cell volume bound. -/
example (hg : SourceBudget g) (ht : 0 < t) (ht' : t < D) (hτ : |τ| = 1)
    (hc : log 2 ≤ 2 * c ^ 2) {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} {f : Ω → X} (hf : Measurable f)
    (read : ∀ n, Ω → Prefix D t τ g n → Bool)
    (hp : ∀ n x, μ {z | read n z = x} ≤
      ENNReal.ofReal (mass (prefixBias D t τ g (linear t c) n) x))
    {K : ℝ} (hK : 0 ≤ K) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hpatch : ∀ᶠ n : ℕ in atTop, ∃ E : Set Ω, μ Eᶜ ≤ ENNReal.ofReal (b n) ∧
      ∀ x, ν (f '' {z | z ∈ E ∧ read n z = x}) ≤
        ENNReal.ofReal (K * (2 : ℝ) ^ (g n - n * t))) :
    μ.map f ⟂ₘ ν := by
  have h := linear_windows hg ht ht' hτ c
  rw [show biasSign c = -1 from if_neg (not_lt.mpr hc)] at h
  exact singular_image hg h hf read hp hK hb hpatch

/-- Distinct analytic germs separate actual measures on any common
measurable space with the prescribed prefix probabilities. -/
example (hg : SourceBudget g) (ht : 0 ≤ t) (ht' : t < D) (hτ : |τ| = 1)
    {q r : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹)
    (hr : AnalyticAt ℝ r 0) (hr₀ : r 0 = 2⁻¹) (hne : ¬ (q =ᶠ[𝓝 0] r))
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (read : ∀ n, X → Prefix D t τ g n → Bool)
    (hμ : ∀ n x, μ {z | read n z = x} ≤ ENNReal.ofReal (mass (prefixBias D t τ g q n) x))
    (hν : ∀ n x, ν {z | read n z = x} ≤ ENNReal.ofReal (mass (prefixBias D t τ g r n) x)) :
    μ ⟂ₘ ν :=
  singular_germs hg ht ht' hτ hq hq₀ hr hr₀ hne read hμ hν

/-- Sparse and unused bits on a single schedule in the zero-dimensional case. -/
example (hg : SourceBudget g) (hD : 0 < D) (hτ : |τ| = 1)
    {tol : ℕ → ℝ} (htol : ∀ n, 0 < tol n) :
    LargeWindows D 0 τ g (fun _ => 2⁻¹) 1 ∧
    ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧ Disjoint (Set.range a) (Set.range b) ∧
      ∀ i, 0 < free (rate D 0 τ (ratio g)) (a i) ∧ 0 < free (rate D 0 τ (ratio g)) (b i) ∧
        i ^ 2 ≤ a i ∧ a i < b i ∧ b i < a (i + 1) ∧ ((1 : ℝ)/2) ^ a (i+1) < tol i :=
  endpoint_bits hg hD hτ htol


/-- The Gδ obstruction and the converse polynomial tests. -/
example {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    (f : X → ProbabilityMeasure Y) (hf : Continuous f)
    (ν : Measure Y) [Measure.OuterRegular ν] :
    IsGδ {x | (f x : Measure Y) ⟂ₘ ν} :=
  Parameters.singular_parameters f hf ν

example {X : Type*} [MetricSpace X] [CompactSpace X] {E : Set X}
    (hE : IsGδ E) (A : Subalgebra ℝ C(X, ℝ)) (hA : A.SeparatesPoints) :
    ∃ p : ℕ → A, (∀ n x, (p n : C(X, ℝ)) x ∈ Set.Icc 0 1) ∧
      (∀ x ∈ E, ∃ᶠ n in atTop, 9/10 ≤ (p n : C(X, ℝ)) x) ∧
      ∀ x ∉ E, ∀ᶠ n in atTop, (p n : C(X, ℝ)) x ≤ 1/10 :=
  Parameters.algebra_tests hE A hA

open scoped ENNReal in
example {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    (f : X → ProbabilityMeasure Y) (hf : Continuous f)
    (ν : Measure Y) [Measure.OuterRegular ν] [SigmaFinite ν] (c : ℝ≥0∞) :
    IsGδ {x | c ≤ (f x : Measure Y).singularPart ν Set.univ} :=
  Parameters.singular_mass_superlevel f hf ν c

end CriticalPartnerStatements
