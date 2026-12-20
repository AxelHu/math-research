import AnalyticOverlaps.FieldTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Recovering a real fractional linear map from its pullbacks

At a noncritical base point, B = (F-F(0))/F' has first jet z and
C = (F-F(0))²/F' has zero first jet. If both are quadratic, the identity
C = (F-F(0)) B recovers F after cancelling just one power of z.
No injectivity assumption or polynomial factorization is needed.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Filter Set Topology

/-- A fractional linear formula with real coefficients, nonzero
determinant and no denominator zeros anywhere on the domain. -/
def ProjectiveOn (Ω : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
    ∀ z ∈ Ω, (c : ℂ) * z + d ≠ 0 ∧
      F z = ((a : ℂ) * z + b) / ((c : ℂ) * z + d)

structure RegularOn (Ω : Set ℂ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F Ω
  noncritical : ∀ z ∈ Ω, deriv F z ≠ 0
  realZero : (F 0).im = 0

def inverseDerivative (F : ℂ → ℂ) (z : ℂ) : ℂ := (deriv F z)⁻¹
def first (F : ℂ → ℂ) (z : ℂ) : ℂ := (F z - F 0) * inverseDerivative F z
def second (F : ℂ → ℂ) (z : ℂ) : ℂ := (F z - F 0) * first F z

variable {Ω : Set ℂ} {F : ℂ → ℂ}

lemma projective_of_centered (hr : (F 0).im = 0) {b c d : ℝ} (hc : c ≠ 0)
    (hd : d ≠ 0) (h : ∀ z ∈ Ω, (F z - F 0) * ((b : ℂ) * z + d) = c * z) :
    ProjectiveOn Ω F := by
  let r := (F 0).re
  have hr0 : (r : ℂ) = F 0 := by simp [r, Complex.ext_iff, hr]
  refine ⟨r * b + c, r * d, b, d, ?_, ?_⟩
  · rw [show (r * b + c) * d - r * d * b = c * d by ring]
    exact mul_ne_zero hc hd
  intro z hz
  have hb : (b : ℂ) * z + d ≠ 0 := by
    intro he
    have hcz : (c : ℂ) * z = 0 := by rw [← h z hz, he, mul_zero]
    have hz0 := (mul_eq_zero.mp hcz).resolve_left (Complex.ofReal_ne_zero.mpr hc)
    apply Complex.ofReal_ne_zero.mpr hd
    simpa [hz0] using he
  refine ⟨hb, (eq_div_iff hb).mpr ?_⟩
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, hr0]
  calc
    _ = (F z - F 0) * ((b : ℂ) * z + d) + F 0 * ((b : ℂ) * z + d) := by ring
    _ = _ := by rw [h z hz]; ring

lemma QuadraticOn.jet (h : QuadraticOn Ω F) (ho : IsOpen Ω) (h0 : 0 ∈ Ω) :
    ∃ d : ℝ, ∀ z ∈ Ω, F z = F 0 + deriv F 0 * z + d * z ^ 2 := by
  obtain ⟨b, c, d, hq⟩ := h
  have he : F =ᶠ[𝓝 0] (fun z => (b : ℂ) + c * z + d * z ^ 2) :=
    (show EqOn F _ Ω from hq).eventuallyEq_of_mem (ho.mem_nhds h0)
  have hv : F 0 = (b : ℂ) := by simpa using hq 0 h0
  have hd : deriv F 0 = (c : ℂ) := by
    have h₁ := ((hasDerivAt_id' (0 : ℂ)).const_mul (c : ℂ)).const_add (b : ℂ)
    have h₂ := ((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul (d : ℂ)
    simpa using ((h₁.add h₂).congr_of_eventuallyEq he).deriv
  exact ⟨d, fun z hz => by rw [hv, hd]; exact hq z hz⟩

lemma AffineOn.jet (h : AffineOn Ω F) (ho : IsOpen Ω) (h0 : 0 ∈ Ω) :
    ∀ z ∈ Ω, F z = F 0 + deriv F 0 * z := by
  obtain ⟨b, c, ha⟩ := h
  have he : F =ᶠ[𝓝 0] (fun z => (b : ℂ) + c * z) :=
    (show EqOn F _ Ω from ha).eventuallyEq_of_mem (ho.mem_nhds h0)
  have hv : F 0 = (b : ℂ) := by simpa using ha 0 h0
  have hd : deriv F 0 = (c : ℂ) := by
    have h₁ := ((hasDerivAt_id' (0 : ℂ)).const_mul (c : ℂ)).const_add (b : ℂ)
    simpa using (h₁.congr_of_eventuallyEq he).deriv
  intro z hz
  rw [hv, hd]
  exact ha z hz

namespace RegularOn

lemma first_deriv (hF : RegularOn Ω F) (h0 : 0 ∈ Ω) :
    HasDerivAt (first F) 1 0 := by
  have h := hF.analytic 0 h0
  have ha : DifferentiableAt ℂ (inverseDerivative F) 0 :=
    h.deriv.differentiableAt.inv (hF.noncritical 0 h0)
  have hb := (h.differentiableAt.hasDerivAt.sub_const (F 0)).mul ha.hasDerivAt
  change HasDerivAt (first F) _ 0 at hb
  simpa [inverseDerivative, mul_inv_cancel₀ (hF.noncritical 0 h0)] using hb

lemma second_deriv (hF : RegularOn Ω F) (h0 : 0 ∈ Ω) :
    HasDerivAt (second F) 0 0 := by
  have h := (hF.analytic 0 h0).differentiableAt.hasDerivAt
  have hc := (h.sub_const (F 0)).mul (hF.first_deriv h0)
  change HasDerivAt (second F) _ 0 at hc
  simpa [first] using hc

theorem projective_of_quadratics (hF : RegularOn Ω F) (ho : IsOpen Ω)
    (h0 : 0 ∈ Ω) (hB : QuadraticOn Ω (first F)) (hC : QuadraticOn Ω (second F)) :
    ProjectiveOn Ω F := by
  obtain ⟨b, hb⟩ := hB.jet ho h0
  obtain ⟨c, hc⟩ := hC.jet ho h0
  have hB0 : first F 0 = 0 := by simp [first]
  have hC0 : second F 0 = 0 := by simp [second]
  have hb' : ∀ z ∈ Ω, first F z = z + b * z ^ 2 := by
    simpa [hB0, (hF.first_deriv h0).deriv] using hb
  have hc' : ∀ z ∈ Ω, second F z = (c : ℂ) * z ^ 2 := by
    simpa [hC0, (hF.second_deriv h0).deriv] using hc
  have hc0 : c ≠ 0 := by
    intro he
    have hz : EqOn (first F) (fun _ => 0) Ω := by
      intro z hz
      have hv : (F z - F 0) * first F z = 0 := by simpa [he, second] using hc' z hz
      rcases mul_eq_zero.mp hv with h | h
      · simp [first, h]
      · exact h
    have hd := (hz.eventuallyEq_of_mem (ho.mem_nhds h0)).deriv_eq
    rw [(hF.first_deriv h0).deriv, deriv_const] at hd
    exact one_ne_zero hd
  refine projective_of_centered hF.realZero (b := b) hc0 (d := 1) one_ne_zero ?_
  intro z hz
  by_cases h : z = 0
  · simp [h]
  apply mul_right_cancel₀ h
  calc
    _ = (F z - F 0) * (z + (b : ℂ) * z ^ 2) := by push_cast; ring
    _ = second F z := by rw [← hb' z hz]; rfl
    _ = _ := by rw [hc' z hz]; ring

theorem projective_of_affines (hF : RegularOn Ω F) (ho : IsOpen Ω)
    (h0 : 0 ∈ Ω) (hA : AffineOn Ω (inverseDerivative F))
    (hB : AffineOn Ω (first F)) : ProjectiveOn Ω F := by
  obtain ⟨d, b, ha⟩ := hA
  have hd : d ≠ 0 := by
    have he := ha 0 h0
    have hn : inverseDerivative F 0 ≠ 0 := inv_ne_zero (hF.noncritical 0 h0)
    intro heq
    exact hn (by simpa [heq] using he)
  refine projective_of_centered hF.realZero (b := b) (c := 1) one_ne_zero hd ?_
  intro z hz
  have hB0 : first F 0 = 0 := by simp [first]
  have he : first F z = z := by
    simpa [hB0, (hF.first_deriv h0).deriv] using hB.jet ho h0 z hz
  rw [add_comm, ← ha z hz, Complex.ofReal_one, one_mul]
  exact he

theorem projective_of_constant (hF : RegularOn Ω F) (ho : IsOpen Ω)
    (hΩ : IsPreconnected Ω) (h0 : 0 ∈ Ω) (hA : ConstantOn Ω (inverseDerivative F)) :
    ProjectiveOn Ω F := by
  obtain ⟨d, hd⟩ := hA
  have hd0 : d ≠ 0 := by
    apply Complex.ofReal_ne_zero.mp
    rw [← hd 0 h0]
    exact inv_ne_zero (hF.noncritical 0 h0)
  let A := fun z : ℂ => F z - (d : ℂ)⁻¹ * z
  have ha : ∀ z ∈ Ω, HasDerivAt A 0 z := by
    intro z hz
    have hdz : deriv F z = (d : ℂ)⁻¹ := by rw [← hd z hz, inverseDerivative, inv_inv]
    have ht := (hF.analytic z hz).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' z).const_mul (d : ℂ)⁻¹)
    change HasDerivAt A _ z at ht
    simpa [hdz] using ht
  have hc (z : ℂ) (hz : z ∈ Ω) : A z = A 0 := ho.is_const_of_deriv_eq_zero hΩ
    (show DifferentiableOn ℂ A Ω from fun z hz => (ha z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (ha z hz).deriv) hz h0
  refine projective_of_centered hF.realZero (b := 0) (c := d⁻¹)
    (inv_ne_zero hd0) (d := 1) one_ne_zero ?_
  intro z hz
  have hz' : F z - (d : ℂ)⁻¹ * z = F 0 := by simpa [A] using hc z hz
  simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, mul_one,
    Complex.ofReal_inv]
  rw [sub_eq_iff_eq_add.mp hz']
  ring

end RegularOn
end AnalyticOverlaps.Field
