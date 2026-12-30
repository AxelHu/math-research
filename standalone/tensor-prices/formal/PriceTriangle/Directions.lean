module
public import PriceTriangle.Exposure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrated geometric bounds

We work with an arbitrary direction measure and three integrable real
projection functions. For the usual isotropic line measure the integrated
distance below is Euclidean distance. The arguments here use only the
integral of the absolute projection difference.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open MeasureTheory

variable {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)

/-- Projection function of an affine combination of the three vertices. -/
def site (a b c : Θ → ℝ) (u v w : ℝ) : Θ → ℝ :=
  fun θ => u*a θ + v*b θ + w*c θ

/-- Integrated distance of two projection functions. -/
def length (a b : Θ → ℝ) : ℝ := ∫ θ, |a θ - b θ| ∂μ

/-- Integrated distance sum above the half perimeter. -/
def gap (a b c s : Θ → ℝ) : ℝ :=
  length μ s a + length μ s b + length μ s c -
    (length μ a b + length μ b c + length μ c a)/2

/-- Mass of lines isolating the first vertex on the same side as the site. -/
def lines (a b c s : Θ → ℝ) : ℝ := ∫ θ, exposure (a θ) (b θ) (c θ) (s θ) ∂μ

theorem lines_nonneg (a b c s : Θ → ℝ) : 0 ≤ lines μ a b c s :=
  integral_nonneg fun _ => exposure_nonneg _ _ _ _

variable {μ} {a b c s : Θ → ℝ}

theorem integrable_site (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (u v w : ℝ) : Integrable (site a b c u v w) μ :=
  ((ha.const_mul u).add (hb.const_mul v)).add (hc.const_mul w)

theorem integrable_exposure (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hs : Integrable s μ) :
    Integrable (fun θ => exposure (a θ) (b θ) (c θ) (s θ)) μ := by
  have h₀ := integrable_zero Θ ℝ μ
  exact (h₀.sup ((hb.inf hc).sub (ha.sup hs))).add
    (h₀.sup ((ha.inf hs).sub (hb.sup hc)))

theorem integrable_charge (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hs : Integrable s μ) :
    Integrable (fun θ => charge (a θ) (b θ) (c θ) (s θ)) μ :=
  ((integrable_exposure ha hb hc hs).add (integrable_exposure hb hc ha hs)).add
    (integrable_exposure hc ha hb hs)

theorem integrable_excess (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hs : Integrable s μ) :
    Integrable (fun θ => excess (a θ) (b θ) (c θ) (s θ)) μ :=
  ((((hs.sub ha).abs).add (hs.sub hb).abs).add (hs.sub hc).abs).sub
    (((((ha.sub hb).abs).add (hb.sub hc).abs).add (hc.sub ha).abs).div_const 2)

theorem integral_charge (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hs : Integrable s μ) :
    (∫ θ, charge (a θ) (b θ) (c θ) (s θ) ∂μ) =
      lines μ a b c s + lines μ b c a s + lines μ c a b s := by
  have h₁ := integrable_exposure ha hb hc hs
  have h₂ := integrable_exposure hb hc ha hs
  have h₃ := integrable_exposure hc ha hb hs
  unfold charge lines
  rw [integral_add (h₁.fun_add h₂) h₃]
  rw [integral_add h₁ h₂]

theorem integral_excess (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hs : Integrable s μ) :
    (∫ θ, excess (a θ) (b θ) (c θ) (s θ) ∂μ) = gap μ a b c s := by
  have h₁ := (hs.sub' ha).abs
  have h₂ := (hs.sub' hb).abs
  have h₃ := (hs.sub' hc).abs
  have h₄ := (ha.sub' hb).abs
  have h₅ := (hb.sub' hc).abs
  have h₆ := (hc.sub' ha).abs
  have h₇ := (h₁.fun_add h₂).fun_add h₃
  have h₈ := (h₄.fun_add h₅).fun_add h₆
  unfold excess gap length
  rw [integral_sub h₇ (h₈.div_const 2),integral_div]
  rw [integral_add (h₁.fun_add h₂) h₃,integral_add (h₄.fun_add h₅) h₆]
  rw [integral_add h₁ h₂,integral_add h₄ h₅]

/-- Inside the triangle the total exposed mass is exactly the distance
sum above the half perimeter. -/
theorem charge_exact (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w=1) :
    let z := site a b c u v w
    lines μ a b c z + lines μ b c a z + lines μ c a b z = gap μ a b c z := by
  dsimp only
  have hi := integrable_site ha hb hc u v w
  rw [← integral_charge ha hb hc hi,← integral_excess ha hb hc hi]
  simp only [site,charge_inside hu hv hw hs]

/-- A lower bound on the distance sum above the half perimeter for
convex combinations gives the same lower bound on the exposed mass
for arbitrary affine combinations. -/
theorem charge_floor (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (κ : ℝ) (hκ : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 →
      κ ≤ gap μ a b c (site a b c x y z))
    {u v w : ℝ} (hs : u+v+w=1) :
    let s := site a b c u v w
    κ ≤ lines μ a b c s + lines μ b c a s + lines μ c a b s := by
  let d := positiveMass u v w
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (positiveMass_ge hs)
  let x := max u 0 / d
  let y := max v 0 / d
  let z := max w 0 / d
  have ht : x+y+z=1 := by
    unfold x y z
    rw [← add_div,← add_div]
    exact div_self hd.ne'
  have hd₀ (r : ℝ) := div_nonneg (le_max_right r 0) hd.le
  apply le_trans (hκ x y z (hd₀ u) (hd₀ v) (hd₀ w) ht)
  have hi := integrable_site ha hb hc u v w
  have hj := integrable_site ha hb hc x y z
  rw [← integral_charge ha hb hc hi,← integral_excess ha hb hc hj]
  apply integral_mono (integrable_excess ha hb hc hj) (integrable_charge ha hb hc hi)
  intro θ
  apply projection_bound hs rfl
  unfold site x y z
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
  exact mul_div_cancel₀ _ hd.ne'

end PhasePrices.Triangle
