import AtomicProfiles

/-! Independent type checks for the main formal results of preprint 242. -/

noncomputable section
open SpectralThresholds MeasureTheory Function Finset Real ProbabilityTheory
open scoped ENNReal

namespace ProfileStatements

/-- The squared spectral approximation error, with no attainment assumption. -/
def err (b : ℕ) (μ : Measure Torus) (r : ℕ) :=
  sInf {a : ℝ | ∃ F : Packet μ (times b),
    F.freq.card ≤ r ∧
    (∫ x, ‖(AddCircle.toCircle x : ℂ) - ∑ c ∈ F.freq, F.part c x‖^2 ∂μ) = a}

lemma err_eq (b : ℕ) (μ : Measure Torus) (r : ℕ) :
    err b μ r = bestSq μ (times b) first r := by
  simp only [err, bestSq, achieved, squaredError, first, Packet.value,
    Finset.sum_apply, Pi.sub_apply]

/-- The lower bound controls all ranks with the same measure. Divergent
budget series are interpreted in the extended nonnegative reals. -/
example {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (s : ℕ → ℝ)
    (hs : ∀ r ≥ 1, 0 ≤ s r) (ha : AntitoneOn s (Set.Ici 1)) :
    ENNReal.ofReal (1-exp (-1/8)) *
      (1 ⊓ (∑' j : ℕ, ENNReal.ofReal (min 1 (((j:ℝ)+1)/m) *
        ((m*2^j:ℕ):ℝ) * s (m*2^j-1))) /
        ENNReal.ofReal (2 * (4 * Real.pi^2 / ((b:ℝ)-1)^2))) ≤
      ⨆ μ : Measure Torus,
        ⨆ _ : IsProbabilityMeasure μ ∧ MeasurePreserving (times b) μ μ ∧
          μ.support.Finite ∧ ∀ r ≥ 1, err b μ r ≤ s r,
          ⨅ A : Finset Torus, ⨅ _ : (A.card:ℝ) ≤ exp (m/16:ℝ), μ (A:Set Torus)ᶜ := by
  simp_rw [err_eq]
  exact AtomicProfiles.envelope_lower hb hm s hs ha

/-- Both support estimates at zero error, using the actual topological support. -/
example {b m : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (μ : Measure Torus) [IsProbabilityMeasure μ] (h : MeasurePreserving (times b) μ μ)
    (hz : err b μ m = 0) :
    (∃ s : Finset Torus, s.card ≤ b^m-1 ∧ μ.support ⊆ (s : Set Torus)) ∧
    ((∃ ω : ℂ, ω^(b-1) = 1 ∧ ∀ x ∈ μ.support,
      (AddCircle.toCircle x : ℂ) ^ (b^m-1) = ω) ∨
      ∃ s : Finset Torus, s.card ≤ 2 * (b^(m-1)-1) ∧ μ.support ⊆ (s : Set Torus)) := by
  rw [err_eq] at hz
  exact ⟨AtomicProfiles.zero_support hb h hz, AtomicProfiles.exact_grid_or_gap hb hm h hz⟩

/-- Every allowed shifted grid attains the first bound. -/
example {b m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) {ω : ℂ} (hω : ω^(b-1) = 1) :
    let S := {x : Torus | (AddCircle.toCircle x : ℂ) ^ (b^m-1) = ω}
    let μ := uniformOn S
    IsProbabilityMeasure μ ∧ MeasurePreserving (times b) μ μ ∧
      μ.support = S ∧ μ.support.Finite ∧ μ.support.ncard = b^m-1 ∧
      err b μ m = 0 := by
  simp only [err_eq]
  exact AtomicProfiles.grid_attains hb hm hω

open AtomicProfiles

/-- Deterministic message cost, prior to taking expectations. -/
example {Φ : ℝ → ℝ} {D : ℝ} {N q : ℕ → ℕ}
    (hn : ∀ x, 0 ≤ Φ x) (hm : Monotone Φ) (hD : 1 ≤ D)
    (h₂ : ∀ x, 1 ≤ x → Φ (2*x) ≤ D * Φ x)
    (hp : ∀ j, 0 < N j) (hN : ∀ j, N (j+1) = 2 * N j)
    (hq : ∀ j, q j ≤ N j) (J : ℕ) :
    Φ (∑ j ∈ range J, (q j:ℝ) * (1 + log (N j / (q j:ℝ)))) ≤ D^3 * Φ 1 +
      16 * D^3 * ∑ j ∈ range J, weight Φ (N j) * q j :=
  message_bound ⟨hn, hm, hD, h₂⟩ hp hN hq J

/-- Finite upper estimate conditional on the actual joint mass table
and the stated prediction bounds. There is no independence premise
between the source and its private messages. -/
example {A D : Type*} [Fintype A] [Fintype D] [DecidableEq A] {n J m t : ℕ}
    (hm : 0 < m) (ht : 0 < t) {u d : ℕ → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hsmall : B * (2 / t + 8 * δ) ≤ 1/4)
    (hd : ∀ j, 0 ≤ d j) (hu : ∀ j, 0 ≤ u j) (hi : d 0 = m)
    (hs : ∀ j, d (j+1) ≤ 2 * u j + d j / 4)
    (hδ : ∑ j ∈ range J, min 1 (((j:ℝ)+1)/m) * u j ≤ δ)
    (w : D → StringAt n J → A → ℝ) (dec : D → StringAt n J → A)
    (hw : ∀ z y x, 0 ≤ w z y x) (p : D → ℝ) (hrow : ∀ z x, ∑ y, w z y x = p z)
    (hp : ∑ z, p z = 1) (he : ∑ z, miss (dec z) (w z) ≤ (Fintype.card A:ℝ) / 4)
    (hc : ∀ j, countMass w j ≤ (Fintype.card A:ℝ) * B * d j) :
    (Fintype.card A:ℝ) ≤ 2 * (16^(t*m) * exp n) :=
  finite_cover hm ht hB hsmall hd hu hi hs hδ w dec hw p hrow hp he hc

/-- The critical kernel has quadratic order even at finite j. -/
example (j : ℕ) :
    j^2 ≤ 8 * ∑ i ∈ range j, min (2^(j-i)) (i+1) ∧
    2 * ∑ i ∈ range j, min (2^(j-i)) (i+1) ≤ j * (j+1) :=
  shannon_kernel j

end ProfileStatements
