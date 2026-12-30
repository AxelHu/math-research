module

public import PriceWeyr.Tests

/-!
# Prices on a model with a comparison cost

The only inputs about cost are pairwise upper and lower inequalities.
They do not presuppose the existence of any price. The converse here
produces an additive cost-dominated price on the model, before any
extension to a larger tensor category.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

open Filter Topology

variable {ι Q M : Type*} [AddCommMonoid M]

/-- The dependence on the coordinate radius is explicit. Neither the
existence of a maximizing coordinate nor a choice of norm is required. -/
structure Comparison (w : M →+ (ι →₀ ℤ)) (d : ι → ℕ)
    (cost : M → M → ℝ) (B K : ℝ) : Prop where
  positive : 0 < B
  loss : 1 ≤ K
  unit (x : M) : cost x 0 ≤ B * pair (degree d) (w x)
  upper (x y : M) : pair (degree d) (w x) = pair (degree d) (w y) →
    ∀ R : ℝ, 0 ≤ R → (∀ i, |((w x - w y) i : ℝ)| ≤ R) → cost x y ≤ (B / 2) * R
  lower (x y : M) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ i, |((w x - w y) i : ℝ)| ≤ R) ∧
      let D := |pair (degree d) (w x) - pair (degree d) (w y)|
      B * (D + max (R - D) 0 / K) ≤ cost x y

/-- On a translation-invariant symmetric cost this is the usual
1-Lipschitz condition. -/
def Dominated (cost : M → M → ℝ) (F : M →+ ℝ) : Prop :=
  ∀ x y, |F x - F y| ≤ cost x y

variable {w : M →+ (ι →₀ ℤ)} {d : ι → ℕ} {cost : M → M → ℝ} {B K : ℝ}
variable {F : M →+ ℝ} {b : ℝ} {a : ι → ℝ}

theorem Comparison.chart (c : Comparison w d cost B K)
    (span : ∀ i, ∃ x y, w x - w y = Finsupp.single i 1)
    (f : Dominated cost F) : Chart w F d (B / 2) :=
  ⟨span, fun x y hxy R hr hz => (f x y).trans (c.upper x y hxy R hr hz)⟩

theorem Comparison.realize (c : Comparison w d cost B K)
    (ha : Summable fun i => |a i|) (h1 : |b| + ∑' i, |a i| ≤ B)
    (h2 : K * ∑' i, |a i| ≤ B) : Dominated cost (price w d b a) := by
  intro x y
  obtain ⟨R,hR,hz,hc⟩ := c.lower x y
  exact (price_expansion w d b ha).le_cost (lt_of_lt_of_le zero_lt_one c.loss)
    h1 h2 x y R hR hz _ rfl _ hc

theorem Comparison.realizes (c : Comparison w d cost B K) :
    Realizes w d (Dominated cost) (B / K) := by
  intro a ha hb
  have hk := lt_of_lt_of_le zero_lt_one c.loss
  have h2 := (le_div_iff₀ hk).mp hb
  rw [mul_comm] at h2
  have h1 : |(0 : ℝ)| + ∑' i, |a i| ≤ B := by
    rw [abs_zero, zero_add]
    exact (le_mul_of_one_le_left (tsum_nonneg fun i => abs_nonneg _) c.loss).trans h2
  exact ⟨_, 0, c.realize ha h1 h2, price_expansion w d 0 ha⟩

variable {v : M →+ ((Q × ℕ) →₀ ℤ)} {δ : Q → ℕ} {obs : ℕ → M → M → Prop}

/-- The exact form and both coefficient bounds already hold for a
single primary label, provided the exponents remain unrestricted. -/
theorem Comparison.unique [Nonempty Q] (c : Comparison v (weights δ) cost B K)
    (col : Columns v) (hδ : ∀ q, 0 < δ q) (f : Dominated cost F) :
    ∃! p : ℝ × (Q × ℕ → ℝ), Expansion v F (weights δ) p.1 p.2 ∧
      |p.1| ≤ B ∧ (∑' i, |p.2 i|) ≤ B / 2 := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨b,a,e,ha⟩ := (c.chart col.span f).expansion_of_abundant (weights_abundant hδ)
  have hf (x : M) : |F x| ≤ B * pair (degree (weights δ)) (v x) := by
    simpa only [map_zero, sub_zero] using (f x 0).trans (c.unit x)
  refine ⟨(b,a), ⟨e, e.slope_le_of_large (col.large q (hδ q)) hf, ha⟩, ?_⟩
  intro p hp
  obtain ⟨h1,h2⟩ := hp.1.unique_of_abundant e (weights_abundant hδ) col.span
  exact Prod.ext h1 h2

theorem Comparison.resolution (c : Comparison v (weights δ) cost B K)
    (t : Tests v δ obs) (f : Dominated cost F) :
    Summable (worst v F (weights δ) obs) ∧ (∑' h, worst v F (weights δ) obs h) ≤ B ∧
      Tendsto (fun h : ℕ => ((h : ℝ) + 1) * worst v F (weights δ) obs h) atTop (𝓝 0) := by
  simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using
    (c.chart t.span f).resolution t.blind.unbounded t.observations

theorem Comparison.domination_iff (c : Comparison v (weights δ) cost B K)
    (t : Tests v δ obs) {u : ℕ → ℝ} (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) :
    (∃ F, Dominated cost F ∧ ∃ r : ℝ, 0 < r ∧
      ∀ h, r * u h ≤ worst v F (weights δ) obs h) ↔ Summable u :=
  Weyr.domination_iff t.blind t.observations (fun _ f => ⟨_, c.chart t.span f⟩)
    c.realizes (div_pos c.positive (lt_of_lt_of_le zero_lt_one c.loss)) hu hm

end PhasePrices.Weyr
