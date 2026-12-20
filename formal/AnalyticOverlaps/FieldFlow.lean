import AnalyticOverlaps.FieldGronwall

/-!
# Realization of compact families of trajectories

A single finite block of exact positive-word comparisons, repeated
with a uniform time mesh, tracks all the prescribed paths. The guard
compact need not be the minimal set swept out by the paths.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω J K : Set ℂ}
variable {f : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {T ε : ℝ}

lemma time_mesh {u : ℝ} (hT : 0 < T) (hu : 0 < u) :
    ∃ (n : ℕ) (t : ℝ), 0 < n ∧ 0 < t ∧ t ≤ u ∧ n * t = T := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T / u)
  have hn' : 0 < (n : ℝ) := (div_pos hT hu).trans hn
  refine ⟨n, T / n, Nat.cast_pos.mp hn', div_pos hT hn', ?_, mul_div_cancel₀ _ hn'.ne'⟩
  rw [div_le_iff₀ hn', mul_comm]
  exact ((div_lt_iff₀ hu).mp hn).le

theorem Available.follow (hf : Available Ω φ f) (ho : IsOpen Ω)
    (hc : IsCompact K) (hk : K ⊆ Ω) (hp : Paths f J K T X)
    (he : 0 < ε) : Follows Ω φ J K T X ε := by
  obtain ⟨L, r, C, hb⟩ := hf.tube ho hc hk
  have hC := hb.positive
  have hr := hb.radius
  let η := min (ε / 2) (min r (ε / 2) / (2 * Real.exp (C * T)))
  have hη : 0 < η := by unfold η; positivity
  have hbudget : 2 * η * Real.exp (C * T) ≤ min r (ε / 2) := by
    rw [mul_comm 2, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨v, hv, hs⟩ := hf.synchronize ho hb.compact hb.outer hη
  let u := min ε (min v (min (r / C) (η / C / C)))
  obtain ⟨n, t, hn, ht, htu, hfinal⟩ := time_mesh hp.time (show 0 < u by unfold u; positivity)
  have hte := htu.trans (min_le_left _ _)
  have htv := htu.trans (min_le_of_right_le (min_le_left _ _))
  have hsmall := htu.trans (min_le_of_right_le (min_le_right _ _))
  have h₁ : C * t ≤ r := (le_div_iff₀' hC).mp (hsmall.trans (min_le_left _ _))
  have h₂ : C * (C * t) ≤ η :=
    (le_div_iff₀' hC).mp ((le_div_iff₀' hC).mp (hsmall.trans (min_le_right _ _)))
  obtain ⟨A, _, htrial⟩ := hs t ht htv
  have sched : Schedule Ω φ K L f A r C η T t ε :=
    ⟨hb, htrial.up, ht, hη, h₁, h₂, min_le_left _ _, hbudget⟩
  exact sched.follows hp hn hte hfinal

/-- The parameter c includes the reverse orientation. -/
def PolynomialFlows (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∀ (P : Polynomial ℝ) (c : ℝ) (J K : Set ℂ) (T : ℝ) (X : ℝ → ℂ → ℂ),
    IsCompact K → K ⊆ Ω → Paths (c • fun z => P.eval₂ (algebraMap ℝ ℂ) z) J K T X →
    ∀ ε : ℝ, 0 < ε → Follows Ω φ J K T X ε

theorem AllTraces.flows (h : AllTraces Ω φ) (ho : IsOpen Ω) : PolynomialFlows Ω φ :=
  fun P c _ _ _ _ hc hk hp _ he => ((h P).scale c).follow ho hc hk hp he

variable {p q : ℕ → List ι} {R S a κ : ℝ} {i j : ι}

/-- A single sequence of fast pairs on a disk generates every real
polynomial flow, unless every original map is real fractional linear.
The paths are inputs, and all approximating words are outputs. -/
theorem polynomial_flows_or_projective
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R)
    (hS : 0 < S) (hroom : closedBall (0 : ℂ) S ⊆ Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hj : φ j 0 ≠ 0)
    (he : ∀ n, (p n).length = (q n).length)
    (hne : ∀ᶠ n : ℕ in atTop, ¬ EqOn (word φ (p n)) (word φ (q n)) Ω)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) S,
      ‖word φ (q n) z - word φ (p n) z‖ ≤ κ ^ (p n).length * δ n) :
    (∀ i, ProjectiveOn Ω (φ i)) ∨ PolynomialFlows Ω φ :=
  (polynomial_traces_or_projective ho hc hR hΩ hS hroom hφ hκ hl hlin ha ha' hj
    he hne hδ hgap).imp_right fun h => h.flows ho

end AnalyticOverlaps.Field
