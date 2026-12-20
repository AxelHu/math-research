import AnalyticOverlaps.LimitObservation
import AnalyticOverlaps.GuardSlots

/-! The lower bound is the guard graph theorem on these particular
nested partitions. The upper bound is the finite observation lemma on
the very same sample space, including the last, unguarded target. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Topology

variable {Λ X Y : Type} [Fintype Λ] {n K r a ℓ : ℕ} {δ γ : ℝ}

section Row
variable [MetricSpace X] [MetricSpace Y]
variable {p : Λ → ℝ} {π : Row Λ n → X} {join : ProductPacket Λ X n K (width r) → Y}

/-- The comparison assumptions refer to a fixed pair, with no
probability or entropy estimate built into this predicate. -/
def ReturnGraphs (p : Λ → ℝ) (π : Row Λ n → X)
    (a r ℓ : ℕ) (δ : ℝ) (join : ProductPacket Λ X n K (width r) → Y) : Prop :=
  ∃ T : LocalTest X (Row Λ (K*n)),
    LocalEndpoints T (atLevel (Fintype.card Λ) a n (r+1))
      (atLevel (Fintype.card Λ) a n r) (rowCode (scale a n r) join) ∧
    ∀ L : ℕ, 2 ≤ L → L ≤ width r → ∀ u v : Row (Row Λ n) L,
      (∀ j, qLabel π a r (v j) = qLabel π a r (u j)) →
      Nonempty (GuardModel p ((L-1)*(K*n))
        (LocalFirst T L (π ∘ u) (π ∘ v) ∘ blocks Λ (L-1) (K*n)) ℓ δ)

theorem row_lower [Nonempty Λ] [Fintype X]
    (hπ : Function.Surjective π)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hn : 1 ≤ n)
    (hγ : 0 ≤ γ) (hr : 4 * γ * ℓ * Real.log 2 ≤ δ)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ*K)
    (h : ReturnGraphs p π a r ℓ δ join) :
    (1-relativeLoss (Fintype.card Λ) n) * width r * slotGain p π a r ≤
      rowInfo p π a r join := by
  obtain ⟨_, ht, hg⟩ := h
  exact entropy_of_guard_graphs hπ hp hp1 hn hγ hr hrate ht hg

end Row

variable {A : ℕ → Type} [∀ n, MetricSpace (A n)]

abbrev Joins (Λ : Type) (A : ℕ → Type) (K : ℕ) :=
  (n r : ℕ) → ProductPacket Λ (A n) n K (width r) → A (lengthRow n K (width r))

/-- The Section 5 input, uniform in the shorter length and in both
labels. No choice of rows or dyadic refinements occurs in it. -/
def CubeBudget (p : Λ → ℝ) (π : ∀ n, Row Λ n → A n) (e : ℕ → ℝ) (c C J : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ m, 1 ≤ m → m ≤ N → CubeAt p (π m) N e c C J

variable [Nonempty Λ] [∀ n, Fintype (A n)]
variable {p : Λ → ℝ} {π : ∀ n, Row Λ n → A n} {joins : Joins Λ A K}
variable {e : ℕ → ℝ} {c C J D χ hRW : ℝ}

theorem rows_upper (hπ : ∀ n, Function.Surjective (π n)) (ha : K+1 ≤ a)
    (hfit : ∀ n r, Fits (π n) (π _) (joins n r))
    (hbudget : CubeBudget p π e c C J) :
    ∀ᶠ n in atTop, ∀ r, rowInfo p (π n) a r (joins n r) ≤
      C * (budget a n r : ℝ) * drop e c (scale a n r) + J := by
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp hbudget
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (Fintype.card Λ),
    eventually_ge_atTop 4] with n hn hm hn4
  intro r
  have hs := sizeOK ha Fintype.card_pos hm hn4 r
  have ht : N₀ ≤ budget a n r := hn.trans (budget_ge (by omega) n r)
  exact row_upper (hπ n) (hfit n r) hs (hN _ ht _ hs.input hs.room)

theorem rows_lower (hπ : ∀ n, Function.Surjective (π n))
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hγ : 0 ≤ γ) (hr : 4 * γ * ℓ * Real.log 2 ≤ δ)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ*K)
    (hg : ∀ᶠ n in atTop, ∀ r, ReturnGraphs p (π n) a r ℓ δ (joins n r)) :
    ∀ᶠ n in atTop, ∀ r, (1-relativeLoss (Fintype.card Λ) n) *
      width r * slotGain p (π n) a r ≤ rowInfo p (π n) a r (joins n r) := by
  filter_upwards [hg, eventually_ge_atTop 1] with n ht hn
  exact fun r => row_lower (hπ n) hp hp1 hn hγ hr hrate (ht r)

/-- Section 9 through the entropy-rate inequality. The hypotheses are
the guard data, the actual product construction, the reports at one
exponent a+1, and the generic observation estimate of Section 5. -/
theorem graph_rate (hπ : ∀ n, Function.Surjective (π n))
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hwalk : Tendsto (fun n : ℕ => walkInfo p π n / n) atTop (𝓝 hRW))
    (ha : K+1 ≤ a) (hγ : 0 ≤ γ) (hr : 4 * γ * ℓ * Real.log 2 ≤ δ)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ*K)
    (hfit : ∀ n r, Fits (π n) (π _) (joins n r))
    (hg : ∀ᶠ n in atTop, ∀ r, ReturnGraphs p (π n) a r ℓ δ (joins n r))
    (hi : InitialInput p π a (D*χ))
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hbudget : CubeBudget p π e c C J) :
    hRW ≤ D*χ :=
  quotient_rate hp hwalk hi he he0 (show 1 ≤ a by omega) hc hC hJ
    (rows_lower hπ hp hp1 hγ hr hrate hg) (rows_upper hπ ha hfit hbudget)

end AnalyticOverlaps.Limit
