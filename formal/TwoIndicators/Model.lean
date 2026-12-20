import TwoIndicators.Paths
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Aggregating the three nonempty membership types. A value t records
the fraction of the common mass assigned to the first test. In an atomic
space only some fractions may be possible. Both endpoints always are. -/

noncomputable section
namespace TwoIndicators

variable {q p A B U V t : ℝ}

def assignment (q A B U V t : ℝ) : ℝ :=
  (A + t*U)^q + (B + (1-t)*V)^q

def disjointCost (q A B U V : ℝ) : ℝ :=
  max ((A + U)^q + B^q) (A^q + (B + V)^q)

theorem assignment_le (hq : 1 ≤ q) (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    assignment q A B U V t ≤ disjointCost q A B U V := by
  have h₁ := (convexOn_rpow hq).2
    (show A+U ∈ Set.Ici (0:ℝ) from add_nonneg ha hu)
    (show A ∈ Set.Ici (0:ℝ) from ha)
    ht.1 (sub_nonneg.mpr ht.2) (show t+(1-t)=1 by ring)
  have h₂ := (convexOn_rpow hq).2
    (show B ∈ Set.Ici (0:ℝ) from hb)
    (show B+V ∈ Set.Ici (0:ℝ) from add_nonneg hb hv)
    ht.1 (sub_nonneg.mpr ht.2) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show t*(A+U)+(1-t)*A = A+t*U by ring] at h₁
  rw [show t*B+(1-t)*(B+V) = B+(1-t)*V by ring] at h₂
  have l : (A+U)^q + B^q ≤ disjointCost q A B U V := le_max_left _ _
  have r : A^q + (B+V)^q ≤ disjointCost q A B U V := le_max_right _ _
  unfold assignment
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left l ht.1,
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr ht.2)]

theorem disjoint_maximum (hq : 1 ≤ q) (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 ≤ U) (hv : 0 ≤ V)
    {T : Set ℝ} (h₀ : 0 ∈ T) (h₁ : 1 ∈ T) (hT : T ⊆ Set.Icc 0 1) :
    IsGreatest (assignment q A B U V '' T) (disjointCost q A B U V) := by
  constructor
  · rcases le_total ((A+U)^q+B^q) (A^q+(B+V)^q) with h|h
    · exact ⟨0,h₀,by simp [assignment,disjointCost,max_eq_right h]⟩
    · exact ⟨1,h₁,by simp [assignment,disjointCost,max_eq_left h]⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact assignment_le hq ha hb hu hv (hT ht)

theorem feasible_iff (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 < U) (hv : 0 < V) :
    Feasible q A B U V ↔ disjointCost q A B U V ≤ 1 := by
  rw [disjointCost, max_le_iff]
  exact ⟨fun h => ⟨h.order₁, h.order₂⟩, fun h => ⟨ha,hb,hu,hv,h.1,h.2⟩⟩

/-- The conversion h = 1/d gives exactly the d^(1-q) coefficient. -/
theorem scaled_mass (hpq : p.HolderConjugate q) {h x : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x) :
    (h ^ p⁻¹ * x)^q = h^(q-1) * x^q := by
  rw [Real.mul_rpow (by positivity) hx, ← Real.rpow_mul hh,
    mul_comm p⁻¹, ← div_eq_mul_inv, hpq.symm.div_conj_eq_sub_one]

theorem cost_identity (hpq : p.HolderConjugate q) {h g x y z : ℝ}
    (hh : 0 ≤ h) (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    disjointCost q (h^p⁻¹*x) (g^p⁻¹*y) (h^p⁻¹*z) (g^p⁻¹*z) =
      max (h^(q-1)*(x+z)^q + g^(q-1)*y^q)
          (h^(q-1)*x^q + g^(q-1)*(y+z)^q) := by
  rw [disjointCost, ← mul_add, ← mul_add,
    scaled_mass hpq hh (add_nonneg hx hz), scaled_mass hpq hh hx,
    scaled_mass hpq hg (add_nonneg hy hz), scaled_mass hpq hg hy]

theorem mixture_identity (hp : 0 < p) {h g x y z l r : ℝ}
    (hh : 0 ≤ h) (hg : 0 ≤ g) (hz : 0 ≤ z) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    mixture p (l^p⁻¹) (r^p⁻¹) (h^p⁻¹*x) (g^p⁻¹*y) (h^p⁻¹*z) (g^p⁻¹*z) =
      (l*h)^p⁻¹*x + (r*g)^p⁻¹*y + (l*h + r*g)^p⁻¹*z := by
  have hlg := mul_nonneg hl hh
  have hrg := mul_nonneg hr hg
  rw [mixture, ← mul_assoc, ← mul_assoc, ← mul_assoc (l^p⁻¹) (h^p⁻¹) z,
    ← mul_assoc (r^p⁻¹) (g^p⁻¹) z, ← Real.mul_rpow hl hh, ← Real.mul_rpow hr hg,
    mul_comm ((l*h)^p⁻¹) z, mul_comm ((r*g)^p⁻¹) z,
    gauge_mul p hp hz (by positivity) (by positivity), gauge,
    Real.rpow_inv_rpow hlg hp.ne', Real.rpow_inv_rpow hrg hp.ne', mul_comm z]

end TwoIndicators
