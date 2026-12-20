import AnalyticOverlaps.LimitParameters

/-! Section 9 on actual map products. The guard histories enter only
through endpoint and finite graph conditions. The other two analytic
inputs are the deterministic reports of Section 4 and the finite
observation estimate of Section 5. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ I : Type} [Fintype Λ] [Nonempty Λ] [MetricSpace I] [CompactSpace I]
variable {f : Λ → C(I,I)} {p : Λ → ℝ}
variable {a K ℓ : ℕ} {δ γ c C₀ J D χ : ℝ} {e : ℕ → ℝ}

def GraphInput (p : Λ → ℝ) (f : Λ → C(I,I)) (K a ℓ : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ r, ReturnGraphs p (value f n) a r ℓ δ
    (assemble (value_onto f) K n r)

/-- The measure inequality at the chosen fixed parameters. No entropy
chain, separation depth, candidate union, or rate limit is an input. -/
theorem rate_at_parameters (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hf : Nonexpanding f)
    (ha : K+1 ≤ a) (hγ : 0 ≤ γ) (hr : 4 * γ * ℓ * Real.log 2 ≤ δ)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ*K)
    (hg : GraphInput p f K a ℓ δ)
    (hi : DoubleReport p f (a+1) (D*χ))
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (hc : 0 < c) (hC : 0 ≤ C₀) (hJ : 0 ≤ J)
    (hbudget : CubeBudget (A := fun _ => C(I,I)) p (mapWord f) e c C₀ J) :
    randomRate hp hp1 hf ≤ D*χ := by
  letI : ∀ n, Fintype (Products f n) := fun n => Set.fintypeRange (mapWord f n)
  exact graph_rate (value_onto f) hp hp1 (walk_converges hp hp1 hf.twoPieces.concat)
    ha hγ hr hrate (fun n r => hf.twoPieces.fits (value_onto f) n K r)
    hg hi.initial he he0 hc hC hJ (cube_value hbudget)

/-- Uniform data before choosing K and a. The comparison length ℓ and
loss δ are fixed first. Each chosen pair K,a may have its own threshold
in n. There is no requirement on the speed of convergence of e. -/
def GuardScheme (p : Λ → ℝ) (f : Λ → C(I,I)) : Prop :=
  ∃ (ℓ K₀ : ℕ) (δ logB : ℝ), 0 < ℓ ∧ 0 < δ ∧
    ∀ K : ℕ, 0 < K → K₀ ≤ K → ℓ ∣ K →
      ∀ a : ℕ, 4*((K : ℝ)+1)*max 1 logB ≤ a → GraphInput p f K a ℓ δ

/-- Both the existence and upper bound for the random walk entropy
of the actual maps, in the first-letter-acts-first convention. -/
theorem entropy_rate (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hf : Nonexpanding f) (hg : GuardScheme p f)
    (hi : ∀ j : ℕ, 0 < j → DoubleReport p f j (D*χ))
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (hc : 0 < c) (hC : 0 ≤ C₀) (hJ : 0 ≤ J)
    (hbudget : CubeBudget (A := fun _ => C(I,I)) p (mapWord f) e c C₀ J) :
    Tendsto (fun n : ℕ => randomInfo p f n / n) atTop (𝓝 (randomRate hp hp1 hf)) ∧
      randomRate hp hp1 hf ≤ D*χ := by
  obtain ⟨ℓ, K₀, δ, logB, hℓ, hδ, hgraphs⟩ := hg
  obtain ⟨γ, K, a, hγ, hr, hK, hmin, hdvd, hrate, ha, hsize⟩ :=
    choose_parameters hℓ hδ (2*bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4) logB K₀
  have hmodel := hgraphs K hK hmin hdvd a hsize
  exact ⟨randomInfo_tendsto hp hp1 hf,
    rate_at_parameters hp hp1 hf ha hγ.le hr hrate.le hmodel
      (hi (a+1) (Nat.succ_pos _)) he he0 hc hC hJ hbudget⟩

end AnalyticOverlaps.Limit
