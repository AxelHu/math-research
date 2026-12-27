import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Turning an address test into an empty annulus

All distances used below are the explicit Euclidean formulas in the
three fixed libraries. The outer ball is closed, covering balls are
open and their centres may lie anywhere in the ambient space.
-/

noncomputable section

namespace IsolatedClusters

variable {E : Type*}

/-- An annulus constant at every sufficiently small outer radius. -/
def Uniform (K : Set E) (d : E → E → ℝ) : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ z ∈ K, ∀ R : ℝ, 0 < R → R < ε →
      ∃ y ∈ K, c * R ≤ d z y ∧ d z y ≤ R

/-- A lower covering law, with a restriction on the two radii. -/
def Law (K : Set E) (d : E → E → ℝ) (scales : ℝ → ℝ → Prop) (s : ℝ) : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ z ∈ K, ∀ R ρ : ℝ, 0 < ρ → ρ < R → R < ε → scales R ρ →
      ∀ P : Finset E, (∀ y ∈ K, d z y ≤ R → ∃ p ∈ P, d p y < ρ) →
        c * (R / ρ) ^ s ≤ (P.card : ℝ)

def lowerExponents (K : Set E) (d : E → E → ℝ) : Set ℝ :=
  {s | 0 ≤ s ∧ Law K d (fun _ _ => True) s}

def spectrumExponents (K : Set E) (d : E → E → ℝ) (θ : ℝ) : Set ℝ :=
  {s | 0 ≤ s ∧ Law K d (fun R ρ => ρ = R ^ θ⁻¹) s}

def quasiExponents (K : Set E) (d : E → E → ℝ) : Set ℝ :=
  {s | 0 ≤ s ∧ ∀ θ : ℝ, 0 < θ → θ < 1 → Law K d (fun R ρ => ρ ≤ R ^ θ⁻¹) s}

theorem law_zero {K : Set E} {d : E → E → ℝ} (hd : ∀ z, d z z = 0)
    (scales : ℝ → ℝ → Prop) : Law K d scales 0 := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  intro z hz R ρ hρ hlt _ _ P hP
  obtain ⟨p, hp, _⟩ := hP z hz (by rw [hd]; exact (hρ.trans hlt).le)
  have hcard : 1 ≤ P.card := Finset.card_pos.mpr ⟨p, hp⟩
  rw [Real.rpow_zero, one_mul]
  exact_mod_cast hcard

/-- Only one prescribed scale relation is needed for this implication. -/
theorem quasi_zero_of_spectrum {K : Set E} {d : E → E → ℝ}
    (hd : ∀ z, d z z = 0) {θ : ℝ} (hp : 0 < θ) (hu : θ < 1)
    (h : spectrumExponents K d θ = {0}) : quasiExponents K d = {0} := by
  ext s
  constructor
  · rintro ⟨hs, he⟩
    obtain ⟨c, ε, hc, hε, hbound⟩ := he θ hp hu
    rw [← h]
    refine ⟨hs, c, ε, hc, hε, ?_⟩
    intro z hz R ρ hρ hlt hR heq
    exact hbound z hz R ρ hρ hlt hR (le_of_eq heq)
  · rintro rfl
    exact ⟨le_rfl, fun _ _ _ => law_zero hd _⟩

/-- Recovery is an assertion about all of K. Selection only concerns
points in the chosen prefix, and size only the selected suffixes. -/
structure Window (K : Set E) (d : E → E → ℝ) (X : E → ℝ)
    (P : E → E) (keep : E → Prop) (z : E) (R ρ : ℝ) : Prop where
  centre : z ∈ K
  recover : ∀ y ∈ K, d z y ≤ R → ∃ v ∈ K, y = P v
  select : ∀ v ∈ K, |X z - X (P v)| ≤ R → keep v
  size : ∀ v ∈ K, keep v → d z (P v) < ρ

def Windows (K : Set E) (d : E → E → ℝ) (X : E → ℝ) : Prop :=
  ∀ L ε : ℝ, 0 < L → 0 < ε →
    ∃ (P : E → E) (keep : E → Prop) (z : E) (R ρ : ℝ),
      0 < ρ ∧ ρ < R ∧ R < ε ∧ L * ρ < R ∧ Window K d X P keep z R ρ

variable {K : Set E} {d : E → E → ℝ} {X : E → ℝ}

theorem Window.annulus {P : E → E} {keep : E → Prop} {z : E} {R ρ : ℝ}
    (h : Window K d X P keep z R ρ) (hx : ∀ x y, |X x - X y| ≤ d x y)
    (y : E) (hy : y ∈ K) (hR : d z y ≤ R) : d z y < ρ := by
  obtain ⟨v, hv, rfl⟩ := h.recover y hy hR
  exact h.size v hv (h.select v hv ((hx z _).trans hR))

theorem Windows.fail_uniform (h : Windows K d X) (hx : ∀ x y, |X x - X y| ≤ d x y) :
    ¬ Uniform K d := by
  rintro ⟨c, ε, hc, hε, hu⟩
  obtain ⟨_, _, z, R, ρ, hρ, hlt, hε', hr, hw⟩ := h c⁻¹ ε (by positivity) hε
  obtain ⟨y, hy, hl, hh⟩ := hu z hw.centre R (hρ.trans hlt) hε'
  exact (hw.annulus hx y hy hh).not_ge (((inv_mul_lt_iff₀ hc).mp hr).le.trans hl)

theorem Windows.lower_zero (h : Windows K d X) (hx : ∀ x y, |X x - X y| ≤ d x y)
    (hd : ∀ z, d z z = 0) : lowerExponents K d = {0} := by
  ext s
  constructor
  · rintro ⟨hs, c, ε, hc, hε, he⟩
    rcases hs.eq_or_lt with h0 | hpos
    · exact Set.mem_singleton_iff.mpr h0.symm
    let L := (1 / c) ^ s⁻¹
    have hL : 0 < L := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨_, _, z, R, ρ, hρ, hlt, hR, hr, hw⟩ := h L ε hL hε
    have hcov := he z hw.centre R ρ hρ hlt hR trivial {z}
      (fun y hy hnear => ⟨z, Finset.mem_singleton_self _, hw.annulus hx y hy hnear⟩)
    have hgt := Real.rpow_lt_rpow hL.le ((lt_div_iff₀ hρ).mpr hr) hpos
    unfold L at hgt
    rw [Real.rpow_inv_rpow (by positivity) hpos.ne'] at hgt
    have h1 : 1 < c * (R / ρ) ^ s := by
      simpa only [mul_comm] using (div_lt_iff₀ hc).mp hgt
    exact False.elim (h1.not_ge (by simpa using hcov))
  · rintro rfl
    exact ⟨le_rfl, law_zero hd _⟩

end IsolatedClusters
