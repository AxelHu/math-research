import CurvedFibres.MainPart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scale and mass budgets of the main factor

Write s for the per-level factor in the source ball estimate and b for
the per-level growth of the number of histories. The condition
s * b ≤ (1/2)^q uses only the slack between source and target dimensions.
-/

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace CurvedFibres

def mesh (u : ℕ) : ℝ := (1 / 2 : ℝ) ^ u

theorem mesh_pos (u : ℕ) : 0 < mesh u := by
  unfold mesh
  positivity

theorem mesh_cover {r : ℝ} (n : ℕ) (hr : mesh n ≤ r) (hr' : r ≤ 1) :
    ∃ u ≤ n, r ≤ mesh u ∧ mesh u ≤ 2 * r := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simpa [mesh] using hr'
    · linarith [mesh_pos 0]
  | succ n ih =>
    by_cases h : mesh n ≤ r
    · obtain ⟨u, hu, h₁, h₂⟩ := ih h
      exact ⟨u, Nat.le_succ_of_le hu, h₁, h₂⟩
    · refine ⟨n, Nat.le_succ n, le_of_not_ge h, ?_⟩
      unfold mesh at hr ⊢
      rw [pow_succ] at hr
      linarith

def budget (A D : ℝ) (q : ℕ) (u : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (A * D * mesh u ^ q)

theorem source_to_budget {A D s b : ℝ} {q : ℕ}
    (hA : 0 ≤ A) (hD : 0 < D) (hs : 0 ≤ s) (hb : 0 < b)
    (hsb : s * b ≤ (1 / 2 : ℝ) ^ q) (u : ℕ) :
    ENNReal.ofReal (A * s ^ u) ≤
      ENNReal.ofReal ((D * b ^ u)⁻¹) * budget A D q u := by
  have hDb : 0 < D * b ^ u := by positivity
  have hpow : (s * b) ^ u ≤ mesh u ^ q := by
    unfold mesh
    rw [← pow_mul, Nat.mul_comm u q, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg hs hb.le) hsb u
  rw [budget, ← ENNReal.ofReal_mul (inv_nonneg.mpr hDb.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_inv_mul_iff₀ hDb]
  calc
    _ = A * D * (s * b) ^ u := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hD.le)

theorem rare_cost {J D b : ℝ} {N u : ℕ}
    (hD : 0 < D) (hb : 0 < b) (hN : (N : ℝ) ≤ J * b ^ u) :
    (N : ℝ≥0∞) * ENNReal.ofReal ((D * b ^ u)⁻¹) ≤ ENNReal.ofReal (J / D) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hD]
  exact (mul_le_mul_of_nonneg_right hN hD.le).trans_eq (by ring)

namespace Split

variable {H A Y I : Type*} [MeasurableSpace H] [MeasurableSpace A]
  [NormedAddCommGroup Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
  (M : Split H A Y) (Λ : Measure H) (P : Measure A)
  [IsProbabilityMeasure Λ] [IsProbabilityMeasure P]

/-- Main-factor restriction. The same restricted measures work at every
centre and every radius in the prescribed interval. -/
theorem main_factor (n q : ℕ) (W : ℕ → Finset I) (d : ℕ → H → I) (m : ℕ → ℕ)
    (hmem : ∀ u ≤ n, ∀ h, d u h ∈ W u)
    (hd : ∀ u ≤ n, M.Matches (d u) (m u))
    (hr : ∀ u ≤ n, M.t ^ m u ≤ mesh u)
    {J D b s L : ℝ} (hD : 0 < D) (hb : 0 < b) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hsb : s * b ≤ (1 / 2 : ℝ) ^ q)
    (hcard : ∀ u ≤ n, ((W u).card : ℝ) ≤ J * b ^ u)
    {e : ℝ≥0∞}
    (hsource : let μ := (Λ.prod P).map M.point
               μ {x | ∃ u ≤ n, ENNReal.ofReal (L * s ^ u) <
                 μ (closedBall x (M.enlargement * (2 * mesh u)))} ≤ e) :
    ∃ ν : H → Measure Y,
      Measurable ν ∧ (∀ h k, M.mainLaw P h = M.mainLaw P k → ν h = ν k) ∧
      (∀ h, ν h ≤ M.mainLaw P h) ∧
      (∫⁻ h, 1 - ν h univ ∂Λ) ≤ e + (n + 1 : ℕ) * ENNReal.ofReal (J / D) ∧
      ∀ h y r, mesh n ≤ r → r ≤ 1 →
        ν h (closedBall y r) ≤ ENNReal.ofReal (L * D * (2 * r) ^ q) := by
  let t : ℕ → ℝ≥0∞ := fun u => ENNReal.ofReal ((D * b ^ u)⁻¹)
  let r₀ := fun u => 2 * mesh u
  have ht : ∀ u ≤ n, 0 < t u := by
    intro u _
    apply ENNReal.ofReal_pos.mpr
    positivity
  have hr₀ : ∀ u ≤ n, M.t ^ m u ≤ r₀ u := by
    intro u hu
    exact (hr u hu).trans (by unfold r₀; linarith [mesh_pos u])
  refine ⟨M.kept P n r₀ (budget L D q), M.measurable_kept P _ _ _,
    M.kept_eq P _ _ _, M.kept_le P _ _ _, ?_, ?_⟩
  · refine (M.discarded_le Λ P n r₀ (budget L D q) t W d m hmem hd hr₀ ht).trans
      (add_le_add ((measure_mono ?_).trans hsource) ?_)
    · rintro y ⟨u, hu, h⟩
      exact ⟨u, hu, lt_of_le_of_lt (source_to_budget hL hD hs hb hsb u) h⟩
    · refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (J / D)) ?_).trans_eq ?_
      · intro u hu
        exact rare_cost hD hb (hcard u (Nat.le_of_lt_succ (Finset.mem_range.mp hu)))
      · rw [Finset.card_range, nsmul_eq_mul]
  · intro h y r hnr hr1
    obtain ⟨u, hu, hu₁, hu₂⟩ := mesh_cover n hnr hr1
    refine (M.kept_ball P n r₀ (budget L D q) h hu y
      (show r + r ≤ r₀ u by unfold r₀; linarith)).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mesh_pos u).le hu₂ q)
        (mul_nonneg hL hD.le))

end Split

end CurvedFibres
