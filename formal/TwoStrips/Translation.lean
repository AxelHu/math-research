import TwoStrips.OrbitLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A nontrivial translation costs energy

The telescoping expression works simultaneously on all fibers. The
denominator of the expression is nonzero at every sampled point.
-/

open Complex

namespace TwoStrips
noncomputable section

def character (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*(2*Real.pi*Complex.I))

theorem character_add (x y : ℝ) : character (x+y) = character x * character y := by
  simp [character, add_mul, Complex.exp_add]

theorem character_eq_one (x : ℝ) : character x = 1 ↔ IntegralReal x := by
  rw [character, Complex.exp_eq_one_iff]
  have hπ : (2*(Real.pi : ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ hπ hn
  · rintro ⟨n,rfl⟩
    exact ⟨n, by simp⟩

theorem character_residue {x y : ℝ} (h : IntegralReal (x-y)) :
    character x = character y := by
  have he := character_add (x-y) y
  rw [sub_add_cancel, (character_eq_one _).mpr h, one_mul] at he
  exact he

theorem character_cost (x : ℝ) : 1 ≤ (character x).re + 32 * sqDist x := by
  have he : character x = character (centered x) :=
    character_residue ⟨round x, by unfold centered; ring⟩
  rw [he, character, ← mul_assoc, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hbound : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have h := mul_le_mul_of_nonneg_right hbound (sq_nonneg (centered x))
  unfold sqDist
  linarith [Real.one_sub_sq_div_two_le_cos (x := centered x * (2 * Real.pi))]

def potential (u j : ℕ) (x : ℝ) : ℝ :=
  (character ((u : ℝ)*x) / (character ((u : ℝ)*j*x) - 1)).re

theorem potential_circle (u j : ℕ) : CircleFunction (potential u j) := by
  rintro x y ⟨n,hn⟩
  have h₁ : character ((u : ℝ)*x) = character ((u : ℝ)*y) :=
    character_residue ⟨(u : ℤ)*n, by push_cast; rw [← hn]; ring⟩
  have h₂ : character ((u : ℝ)*j*x) = character ((u : ℝ)*j*y) :=
    character_residue ⟨(u : ℤ)*j*n, by push_cast; rw [← hn]; ring⟩
  unfold potential
  rw [h₁,h₂]

theorem potential_increment {u j d : ℕ} {x : ℝ}
    (hx : HasOrder d x) (h₁ : ¬ d ∣ u*j) (h₂ : d ∣ u*j^2) :
    potential u j ((1+(j : ℝ))*x) =
      potential u j x + (character ((u : ℝ)*x)).re := by
  have hne : character ((u : ℝ)*j*x) - 1 ≠ 0 := by
    rw [Ne, sub_eq_zero, character_eq_one]
    intro h
    apply h₁
    exact_mod_cast (hx ((u : ℤ)*j)).mp (by simpa using h)
  have he : character ((u : ℝ)*j*((1+(j : ℝ))*x)) = character ((u : ℝ)*j*x) := by
    apply character_residue
    rw [show (u : ℝ)*j*((1+(j : ℝ))*x)-u*j*x = (((u : ℤ)*j^2 : ℤ) : ℝ)*x by
      push_cast; ring]
    exact (hx _).mpr (by exact_mod_cast h₂)
  unfold potential
  rw [he, show (u : ℝ)*((1+(j : ℝ))*x) = u*x + u*j*x by ring,
    character_add, ← Complex.add_re]
  apply congrArg Complex.re
  apply (div_eq_iff hne).mpr
  rw [add_mul, div_mul_cancel₀ _ hne]
  ring

namespace OrbitLaw

variable {Ω : Type} [Fintype Ω] {P Q d : ℕ} (μ : OrbitLaw P Q d Ω)

theorem translation_cost {n j u : ℕ} (hn : Q^n = 1+j)
    (h₁ : ¬ d ∣ u*j) (h₂ : d ∣ u*j^2) : 1 ≤ 32 * μ.imageEnergy u := by
  have he : (Q : ℝ)^n = 1+(j : ℝ) := by exact_mod_cast hn
  have hmean : μ.mean (fun x => potential u j x + 1) ≤
      μ.mean (fun x => potential u j ((Q : ℝ)^n*x) + 32 * sqDist ((u : ℝ)*x)) := by
    apply μ.mean_mono
    intro x hx
    rw [he, potential_increment hx h₁ h₂]
    linarith [character_cost ((u : ℝ)*x)]
  rw [μ.mean_add (potential u j) (fun _ => 1),
    μ.mean_add (fun x => potential u j ((Q : ℝ)^n*x))
      (fun x => 32 * sqDist ((u : ℝ)*x)),
    μ.mean_const, μ.mean_Q (potential_circle u j) n,
    μ.mean_smul 32 (fun x => sqDist ((u : ℝ)*x))] at hmean
  unfold imageEnergy
  push_cast
  linarith

end OrbitLaw
end
end TwoStrips
