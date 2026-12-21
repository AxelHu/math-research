import PinnedProfiles.Light

/-! Pay a simultaneous noise test once. Find genuine representatives in all heavy siblings. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Ω I : Type*} [Fintype Ω] [Fintype I] (μ : Law Ω) (f : ℕ → Ω → I)

def accurate (J : ℕ) (p : ℝ) (noise : Ω → Prop) (x : Ω) : Prop :=
  ∀ i < J, μ.conditional (f i) (fun y => mark (noise y)) x < p / 2

theorem markov (Y : Ω → ℝ) (hy : ∀ x, 0 ≤ Y x) {p : ℝ} (hp : 0 < p) :
    μ.mass (fun x => p ≤ Y x) ≤ μ.ev Y / p := by
  rw [← Law.ev_indicator,le_div_iff₀ hp,mul_comm,← Law.ev_scale]
  apply Law.ev_mono
  intro x _
  by_cases hx : p ≤ Y x
  · simp [mark,hx]
  · simpa [mark,hx] using hy x

theorem inaccurate_mass (J : ℕ) {p : ℝ} (hp : 0 < p) (noise : Ω → Prop) :
    μ.mass (fun x => ¬accurate μ f J p noise x) ≤ J * (μ.mass noise / (p/2)) := by
  let Y i := μ.conditional (f i) (fun y => mark (noise y))
  have h (i : ℕ) (x : Ω) : 0 ≤ Y i x := by
    unfold Y Law.conditional
    rw [Law.ev_indicator]
    exact Law.mass_nonneg _ _
  have he (i) : μ.mass (fun x => p/2 ≤ Y i x) ≤ μ.mass noise / (p/2) := by
    have hh := markov μ (Y i) (h i) (show 0 < p/2 by positivity)
    unfold Y at *
    rwa [Law.ev_conditional,Law.ev_indicator] at hh
  refine (μ.mass_cover _ (range J) (fun i x => p/2 ≤ Y i x) ?_).trans ?_
  · intro x hx
    by_contra hn
    exact hx (fun i hi => lt_of_not_ge (fun hs => hn ⟨i,mem_range.mpr hi,hs⟩))
  · exact (sum_le_sum (s := range J) fun i _ => he i).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul])

omit [Fintype I] in
theorem heavy_sibling {J i : ℕ} (hn : Nested f J) (hi : i < J)
    {noise : Ω → Prop} {p : ℝ} (hp : 0 < p) {x y}
    (hx : 0 < μ.w x) (ha : accurate μ f J p noise x)
    (hy : f i y = f i x) (hh : ¬light μ f p i y) :
    ∃ z, 0 < μ.w z ∧ f (i+1) z = f (i+1) y ∧ ¬noise z := by
  let π := μ.fibre (f i) (f i x)
  let S z := f (i+1) z = f (i+1) y
  have h1 : p ≤ π.mass S := by
    change p ≤ (μ.fibre (f i) (f i x)).massAt (f (i+1)) y
    rw [μ.fibre_child (g := f (i+1)) (hn _ _ (Nat.le_succ i) hi) hx hy,
      le_div_iff₀ (μ.massAt_pos _ hx)]
    have hq : μ.massAt (f i) y = μ.massAt (f i) x := by rw [Law.massAt,Law.massAt,hy]
    rw [← hq]
    exact le_of_not_gt hh
  have h2 : π.mass noise < p/2 := by
    have ht := ha i hi
    rwa [Law.conditional,Law.ev_indicator] at ht
  have h3 : 0 < π.mass (fun z => S z ∧ ¬ noise z) := by
    have he := π.mass_mono (A := S) (B := fun z => noise z ∨ (S z ∧ ¬ noise z))
      (fun z hz => or_iff_not_imp_left.mpr (fun hn => ⟨hz,hn⟩))
    linarith [he.trans (π.mass_or _ _)]
  obtain ⟨z,⟨hz,hz'⟩,hw⟩ := π.positive_atom _ h3
  exact ⟨z,(μ.in_fibre _ hx hw).2,hz,hz'⟩

end PinnedProfiles
