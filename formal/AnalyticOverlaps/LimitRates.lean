import AnalyticOverlaps.LimitPartitions

/-! Passage to the entropy rate from the two estimates for a single
observed row. The initial input concerns a different, more accurate
report and is not an entropy bound for a connected component. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ : Type} {A : ℕ → Type} [Fintype Λ]
variable {π : ∀ n, Row Λ n → A n} {p : Λ → ℝ}
variable {a : ℕ} {c C J D χ hRW : ℝ} {e : ℕ → ℝ}

def walkInfo (p : Λ → ℝ) (π : ∀ n, Row Λ n → A n) (n : ℕ) :=
  info (wordLaw p n) (π n)

variable [∀ n, MetricSpace (A n)]

def firstInfo (p : Λ → ℝ) (π : ∀ n, Row Λ n → A n) (a n : ℕ) :=
  info (wordLaw p n) (qLabel (π n) a 0)

/-- The deterministic report of Section 4 at one exponent a+1. -/
def InitialInput (p : Λ → ℝ) (π : ∀ n, Row Λ n → A n) (a : ℕ) (s : ℝ) : Prop :=
  ∃ err : ℕ → ℝ, Tendsto (fun n : ℕ => err n / n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ S : Type, ∃ R : Row Λ n → S,
      info (wordLaw p n) R ≤ n*s + err n ∧
      ∀ x y, R y = R x → dist (π n y) (π n x) ≤ tiny (scale (a+1) n 0)

lemma initial_bound [Nonempty Λ] {s : ℝ} (hp : ∀ i, 0 < p i) (ha : 1 ≤ a)
    (hi : InitialInput p π a s) :
    ∃ err : ℕ → ℝ, Tendsto (fun n : ℕ => err n / n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, firstInfo p π a n ≤ n*s + err n := by
  obtain ⟨err, herr, hs⟩ := hi
  refine ⟨err, herr, ?_⟩
  filter_upwards [hs, eventually_ge_atTop (Fintype.card Λ)] with n h hn
  obtain ⟨_, R, hcost, hR⟩ := h
  exact (initial_info hp ha hn (π n) R hR).trans hcost

variable [∀ n, Fintype (A n)] {Z : ℕ → ℕ → ℝ}

/-- The sum of all conditional refinements is o(n), as an actual
limit of the difference of the two label entropies. -/
theorem quotient_tendsto (hp : ∀ i, 0 < p i)
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (ha : 1 ≤ a) (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hl : ∀ᶠ n in atTop, ∀ r,
      (1-relativeLoss (Fintype.card Λ) n) * width r * slotGain p (π n) a r ≤ Z n r)
    (hu : ∀ᶠ n in atTop, ∀ r,
      Z n r ≤ C * (budget a n r : ℝ) * drop e c (scale a n r) + J) :
    Tendsto (fun n : ℕ => (walkInfo p π n - firstInfo p π a n) / n) atTop (𝓝 0) := by
  apply refinement_tendsto he he0 ha hc hC hJ
    (fun n => slotGain_nonneg hp (π n) a) _ hl hu
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact slotGain_sum hp ha hn (π n)

/-- No interchange of limits, and no rate of convergence for e. -/
theorem quotient_rate [Nonempty Λ] (hp : ∀ i, 0 < p i)
    (hwalk : Tendsto (fun n : ℕ => walkInfo p π n / n) atTop (𝓝 hRW))
    (hi : InitialInput p π a (D*χ))
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (ha : 1 ≤ a) (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hl : ∀ᶠ n in atTop, ∀ r,
      (1-relativeLoss (Fintype.card Λ) n) * width r * slotGain p (π n) a r ≤ Z n r)
    (hu : ∀ᶠ n in atTop, ∀ r,
      Z n r ≤ C * (budget a n r : ℝ) * drop e c (scale a n r) + J) :
    hRW ≤ D*χ := by
  obtain ⟨_, hres, hinit⟩ := initial_bound hp ha hi
  exact rate_of_report hwalk hres hinit
    (quotient_tendsto hp he he0 ha hc hC hJ hl hu)

end AnalyticOverlaps.Limit
