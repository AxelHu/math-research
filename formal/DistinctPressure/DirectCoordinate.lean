import DistinctPressure.DirectInjective
import DistinctPressure.DirectMarker
import Mathlib.Tactic.FieldSimp

/-! The pullback action in a common linearizing coordinate. -/

noncomputable section

open Set

namespace DistinctPressure

variable {I : Set ℝ} {V ι : Type*} [AddCommGroup V] [Module ℝ V]

namespace MarkerChart

variable (h : MarkerChart I)

theorem regular {x : ℝ} (hx : x ∈ I) : deriv h.C x ≠ 0 :=
  right_ne_zero_of_mul_eq_one (h.deriv_mul hx)

theorem inv_regular {x : ℝ} (hx : x ∈ I) : deriv h.L (h.C x) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (h.deriv_mul hx)

def conjugate (f : ι → ℝ → ℝ) (i : ι) (y : ℝ) : ℝ := h.C (f i (h.L y))

theorem conjugate_apply (f : ι → ℝ → ℝ) (i : ι) {x : ℝ} (hx : x ∈ I) :
    h.conjugate f i (h.C x) = h.C (f i x) := by
  rw [conjugate, h.left hx]

theorem conjugate_deriv {f : ι → ℝ → ℝ} {i : ι} {x : ℝ}
    (hx : x ∈ I) (hf : f i x ∈ I) (hd : deriv (f i) x ≠ 0) :
    deriv (h.conjugate f i) (h.C x) =
      deriv h.C (f i x) * (deriv (f i) x * deriv h.L (h.C x)) := by
  have h₁ : HasDerivAt (f i) (deriv (f i) x) (h.L (h.C x)) := by
    rw [h.left hx]
    exact (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  have h₂ : HasDerivAt h.C (deriv h.C (f i x)) ((f i ∘ h.L) (h.C x)) := by
    rw [Function.comp_apply, h.left hx]
    exact (h.analytic _ hf).differentiableAt.hasDerivAt
  exact (h₂.comp _ (h₁.comp _ (h.invAnalytic x hx).differentiableAt.hasDerivAt)).deriv

end MarkerChart

namespace GermFields

variable (G : GermFields I V) (h : MarkerChart I)

/-- A vector field in the new coordinate is multiplied by the coordinate
derivative, evaluated at the inverse image. -/
def push : GermFields (h.C '' I) V where
  read :=
    { toFun := fun v y => G.f v (h.L y) * deriv h.C (h.L y)
      map_add' := by
        intro v w
        funext y
        obtain ⟨y, x, hx, rfl⟩ := y
        have he := congrFun (map_add G.read v w) (⟨x,hx⟩ : I)
        simp only [Pi.add_apply, G.agree] at he
        simp only [Pi.add_apply, h.left hx, he, add_mul]
      map_smul' := by
        intro c v
        funext y
        obtain ⟨y, x, hx, rfl⟩ := y
        have he := congrFun (map_smul G.read c v) (⟨x,hx⟩ : I)
        simp only [Pi.smul_apply, G.agree, smul_eq_mul] at he
        simp only [Pi.smul_apply, h.left hx, he, smul_eq_mul, RingHom.id_apply, mul_assoc] }
  faithful := by
    intro v w he
    apply G.faithful
    ext x
    rw [G.agree, G.agree]
    have hh := congrFun he (⟨h.C x, mem_image_of_mem _ x.property⟩ : h.C '' I)
    change G.f v (h.L (h.C x)) * deriv h.C (h.L (h.C x)) =
      G.f w (h.L (h.C x)) * deriv h.C (h.L (h.C x)) at hh
    rw [h.left x.property] at hh
    exact mul_right_cancel₀ (h.regular x.property) hh
  f v y := G.f v (h.L y) * deriv h.C (h.L y)
  analytic := by
    rintro v _ ⟨x,hx,rfl⟩
    have hi := h.invAnalytic x hx
    exact ((G.analytic v x hx).comp_of_eq hi (h.left hx)).mul
      ((h.analytic x hx).deriv.comp_of_eq hi (h.left hx))
  agree _ _ := rfl

theorem push_apply (v : V) {x : ℝ} (hx : x ∈ I) :
    (G.push h).f v (h.C x) = G.f v x * deriv h.C x := by
  change G.f v (h.L (h.C x)) * deriv h.C (h.L (h.C x)) = _
  rw [h.left hx]

end GermFields

theorem PullsBack.conjugate {G : GermFields I V} {T : ι → V →ₗ[ℝ] V}
    {f : ι → ℝ → ℝ} (ht : PullsBack G T f) (h : MarkerChart I)
    (hm : ∀ i, MapsTo (f i) I I) (hr : ∀ i x, x ∈ I → deriv (f i) x ≠ 0) :
    PullsBack (G.push h) T (h.conjugate f) := by
  rintro i v _ ⟨x,hx,rfl⟩
  have hd := hr i x hx
  have hi := hm i hx
  rw [G.push_apply h _ hx, ht i v x hx, h.conjugate_apply f i hx, G.push_apply h _ hi,
    h.conjugate_deriv hx hi hd, eq_inv_of_mul_eq_one_left (h.deriv_mul hx)]
  have h₁ := h.regular hx
  have h₂ := h.regular hi
  field_simp

end DistinctPressure
