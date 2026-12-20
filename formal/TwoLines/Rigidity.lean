import TwoLines.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# An obstruction to a common affine conjugacy

The derivative of a real conformal coordinate can be any scaled
orthogonal map at each point.  At a fixed point of a branch, this
already determines the norm ratio of the putative affine part.
The same ratio at a mixed two-cycle has to be the product of the
two fixed point ratios.
-/

namespace TwoLines

noncomputable section

open Filter Topology

/-- Only the differential on the open domain is needed. -/
def RegularChart (g : ℂ → ℂ) (V : Set ℂ) : Prop :=
  ∀ z ∈ V, ∃ (L : ℂ ≃L[ℝ] ℂ) (c : ℝ),
    0 < c ∧ HasFDerivAt g (L : ℂ →L[ℝ] ℂ) z ∧
      ∀ v : ℂ, ‖L v‖ = c * ‖v‖

/-- Intertwining on the domain, without fixing the target domain. -/
def AffineIn (f g : ℂ → ℂ) (V : Set ℂ) (A : ℂ →L[ℝ] ℂ) (b : ℂ) : Prop :=
  ∀ z ∈ V, g (f z) = A (g z) + b

set_option backward.isDefEq.respectTransparency false in
theorem norm_of_affine_at_fixed {g h : ℂ → ℂ} {V : Set ℂ}
    {A : ℂ →L[ℝ] ℂ} {b x d : ℂ} (ho : IsOpen V) (hg : RegularChart g V)
    (he : AffineIn h g V A b) (hx : x ∈ V) (hfix : h x = x)
    (hd : HasDerivAt h d x) (u : ℂ) : ‖A u‖ = ‖d‖ * ‖u‖ := by
  obtain ⟨L, c, _, hL, hn⟩ := hg x hx
  have hg' : HasFDerivAt g (L : ℂ →L[ℝ] ℂ) (h x) := by
    rw [hfix]
    exact hL
  have hhd : HasFDerivAt h
      ((ContinuousLinearMap.smulRight 1 d : ℂ →L[ℂ] ℂ).restrictScalars ℝ) x :=
    hd.hasFDerivAt.restrictScalars ℝ
  have hleft := hg'.comp x hhd
  have hright := ((A.hasFDerivAt.comp x hL).add_const b)
  have heq : g ∘ h =ᶠ[𝓝 x] (fun z => A (g z) + b) :=
    Filter.mem_of_superset (ho.mem_nhds hx) (fun z hz => he z hz)
  have hc := hleft.unique (hright.congr_of_eventuallyEq heq)
  obtain ⟨v, rfl⟩ := L.surjective u
  have hv : L (v * d) = A (L v) := DFunLike.congr_fun hc v
  rw [← hv, hn, hn, norm_mul]
  ring

theorem ratio_on_two_cycle {g h k : ℂ → ℂ} {V : Set ℂ}
    {A B : ℂ →L[ℝ] ℂ} {a b x y z d e r t : ℂ}
    (ho : IsOpen V) (hg : RegularChart g V)
    (hh : AffineIn h g V A a) (hk : AffineIn k g V B b)
    (hmap : Set.MapsTo k V V)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hfix : h x = x) (kfix : k y = y) (hmix : h (k z) = z)
    (hd : HasDerivAt h d x) (he : HasDerivAt k e y)
    (hr : HasDerivAt h r (k z)) (ht : HasDerivAt k t z) :
    ‖r‖ * ‖t‖ = ‖d‖ * ‖e‖ := by
  have hcomp : AffineIn (h ∘ k) g V (A.comp B) (A b + a) := by
    intro w hw
    rw [Function.comp_apply, hh _ (hmap hw), hk _ hw,
      map_add, ContinuousLinearMap.comp_apply, add_assoc]
  have H := norm_of_affine_at_fixed ho hg hcomp hz hmix (hr.comp z ht) 1
  rw [ContinuousLinearMap.comp_apply, norm_of_affine_at_fixed ho hg hh hx hfix hd,
    norm_of_affine_at_fixed ho hg hk hy kfix he, norm_one, mul_one, mul_one,
    norm_mul] at H
  exact H.symm

end
end TwoLines
