import SpectralThresholds.Circle
import Mathlib.Dynamics.PeriodicPts.Defs

/-! The ergodic conclusion is uniformity on one cycle. -/

noncomputable section
namespace SpectralThresholds
open MeasureTheory Filter Function

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {b : ℕ}

def OneCycle (μ : Measure Torus) (b : ℕ) : Prop :=
  ∃ (x : Torus) (n : ℕ), 0 < n ∧ (times b)^[n] x = x ∧ μ {x} ≠ 0 ∧
    (∀ j < n, μ {(times b)^[j] x} = μ {x}) ∧
    (∀ᵐ y ∂μ, ∃ j < n, (times b)^[j] x = y)

omit [IsProbabilityMeasure μ] in
lemma mass_grows (h : MeasurePreserving (times b) μ μ) (x : Torus) (j : ℕ) :
    μ {x} ≤ μ {(times b)^[j] x} := by
  have hs := ((measurableSet_singleton ((times b)^[j] x)).nullMeasurableSet (μ := μ))
  rw [← (h.iterate j).measure_preimage hs]
  exact measure_mono <| Set.singleton_subset_iff.mpr rfl

lemma no_null_rationals (μ : Measure Torus) :
    ∀ᵐ x ∂μ, ∀ q : ℚ, ((q : ℝ) : Torus) = x → μ {x} ≠ 0 := by
  apply ae_all_iff.mpr
  intro q
  by_cases hs : μ {((q : ℝ) : Torus)} = 0
  · have hh : ∀ᵐ x ∂μ, x ≠ ((q : ℝ) : Torus) := by
      rw [ae_iff]
      simpa using hs
    exact hh.mono fun _ hx h => (hx h.symm).elim
  · exact Eventually.of_forall fun _ h => h ▸ hs

lemma cycle_of_periodic (hb : 2 ≤ b) (h : Ergodic (times b) μ)
    (hp : ∀ᵐ x ∂μ, ∃ n : ℕ, 0 < n ∧ (times b)^[n] x = x) :
    OneCycle μ b := by
  obtain ⟨x, ⟨n, hn, hx⟩, hq⟩ := (hp.and (no_null_rationals μ)).exists
  obtain ⟨q, hq'⟩ := rational_of_period hb hn hx
  have hμ := hq q hq'
  refine ⟨x, n, hn, hx, hμ, ?_, ?_⟩
  · intro j hj
    have he := mass_grows h.toMeasurePreserving ((times b)^[j] x) (n-j)
    rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, hx] at he
    exact le_antisymm he (mass_grows h.toMeasurePreserving x j)
  · let s := Set.range fun j : ℕ => (times b)^[j] x
    have hf : s ≤ᵐ[μ] (times b) ⁻¹' s := by
      refine Eventually.of_forall fun y hy => ?_
      obtain ⟨j, rfl⟩ := hy
      exact ⟨j+1, iterate_succ_apply' _ j _⟩
    have hs : MeasurableSet s := (Set.countable_range _).measurableSet
    rcases h.ae_empty_or_univ_of_ae_le_preimage hs.nullMeasurableSet hf with h₀|h₁
    · have hsub : ({x} : Set Torus) ⊆ s := Set.singleton_subset_iff.mpr ⟨0,rfl⟩
      exact (hμ (measure_mono_null hsub (ae_eq_empty.mp h₀))).elim
    · have ha : ∀ᵐ y ∂μ, y ∈ s := ae_iff.mpr (ae_eq_univ.mp h₁)
      filter_upwards [ha] with y hy
      obtain ⟨j, rfl⟩ := hy
      have hx' : IsPeriodicPt (times b) n x := hx
      exact ⟨j%n, Nat.mod_lt j hn, hx'.iterate_mod_apply j⟩

theorem ergodic_dyadic_gap (hb : 2 ≤ b) (h : Ergodic (times b) μ) :
    OneCycle μ b ∨ ∃ᶠ j : ℕ in atTop,
      1 ≤ 32 * (2:ℝ)^j * ((b : ℝ)/2)^2 * bestSq μ (times b) first (2^j) := by
  classical
  by_cases hc : OneCycle μ b
  · exact Or.inl hc
  right
  intro hent
  have tail : ∀ᶠ j : ℕ in atTop,
      32 * (2:ℝ)^j * ((b : ℝ)/2)^2 * bestSq μ (times b) first (2^j) < 1 :=
    hent.mono fun _ hx => lt_of_not_ge hx
  obtain ⟨J,hJ⟩ := eventually_atTop.mp tail
  let C := fun j : ℕ => 32 * (2:ℝ)^j * ((b : ℝ)/2)^2
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp (j) : 0 < C j := by
    unfold C
    positivity
  have he (j : ℕ) : ∃ G : Packet μ (times b),
      G.freq.card ≤ 2^j ∧ (J ≤ j → C j * squaredError first G ≤ 1) := by
    by_cases hj : J ≤ j
    · let d := 1 / C j - bestSq μ (times b) first (2^j)
      have hd : 0 < d := sub_pos.mpr ((lt_div_iff₀' (hp j)).mpr (hJ j hj))
      obtain ⟨G, hg, hu⟩ := approximate μ (times b) first (2^j) hd
      refine ⟨G,hg, fun _ => (le_div_iff₀' (hp j)).mp ?_⟩
      unfold d at hu
      linarith only [hu]
    · obtain ⟨G, hg, _⟩ := approximate μ (times b) first (2^j) zero_lt_one
      exact ⟨G,hg,fun h' => (hj h').elim⟩
  choose F hF ht using he
  apply hc
  apply cycle_of_periodic hb h
  filter_upwards [periodic_of_conditional (first_coordinate hb h.toMeasurePreserving)
    first_injective F hF,
    ae_all_iff.mpr (fun j => residual_constant h first (F j))] with x hx heq
  refine hx ⟨J,fun j hj => ?_⟩
  change C j * residual first (F j) x ≤ 1
  rw [heq j]
  exact ht j hj

end SpectralThresholds
