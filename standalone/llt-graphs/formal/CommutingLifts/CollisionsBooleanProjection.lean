module
public import CommutingLifts.CollisionsBooleanSpline

/-!
# Incidence vectors in the genuine projected spline filtration
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Equiv Finset Module
open scoped Classical

namespace Boolean
variable {U K : Type*} [LinearOrder U] [Field K] {b r k n : ℕ}

open Regular
variable [Fintype U] (B : Finset U)

open MvPolynomial Cumulants.Restrictions
variable {C T : Type*} [LinearOrder C] [LinearOrder T] [Fintype C] [Fintype T]
    {g : Grid U C T} {s : ℕ} (D : g.Setting s) (E : Finset U)


variable (hc : Function.Injective g.col)

omit [Fintype U] [Fintype C] [Fintype T] in
include hc in
theorem flat (u : U) : g.level u = 0 := by
  obtain ⟨v,hv,he⟩ := g.full (g.col u) _ le_rfl ((g.low u).trans (g.high u))
  rw [hc hv] at he
  rw [Grid.level,he,sub_self]
  rfl

omit [Fintype T] in
include hc in
theorem unit_denominator (K : Type*) [Field K] : g.denominator K = 1 := by
  apply prod_eq_one
  intro p _
  have h : IsEmpty (g.Mark p) :=
    ⟨fun e => absurd e.property.2 (by rw [flat hc,flat hc];exact lt_irrefl _ )⟩
  simp [Grid.base]

omit [Fintype C] [Fintype T] in
include hc in
theorem trivial_group : g.group = {1} := by
  ext σ
  rw [Grid.group,mem_filter,mem_singleton]
  exact ⟨fun h => Equiv.ext (fun u => hc (h.2 u)),fun h => ⟨mem_univ _,by rw [h];exact fun _ => rfl⟩⟩

omit [Fintype T] in
include hc in
theorem image (K : Type*) [Field K] (w : Std U) :
    g.project (standard U) (mon E K) w = ∏ t ∈ E, X (g.tag (((std U).symm w)⁻¹ t)) := by
  have hq (x : MvPolynomial C K) : g.quotient x = x := by
    simpa only [unit_denominator hc,one_mul] using g.cancel x
  rw [Grid.project,hq,Grid.expand,trivial_group hc,sum_singleton,act_one]
  simp only [map_one,Int.cast_one,Units.val_one,one_mul,mon,map_prod,Grid.column_X,
    Grid.diagram,aeval_X,Grid.tag]

include hc in
theorem lift (h : Function.Injective D.c) (π : Part s) (u : T → K)
    (hu : ∀ v, u (g.tag v) = if v ∈ B then 1 else 0) :
    incidence B K E ∈ piece D π u E.card := by
  have hv : g.project (standard U) (mon E K) ∈ Bridge.space D (standard U) K π := by
    obtain ⟨x,hx⟩ := D.span (standard U) π (spline E K _)
    rw [Bridge.scale_frame D _ h,Matrix.smul_mulVec,← Matrix.mulVec_smul] at hx
    exact ⟨_,hx⟩
  have hh (w : Std U) : (g.project (standard U) (mon E K) w).IsHomogeneous E.card := by
    rw [image E hc]
    simpa using IsHomogeneous.prod E _ (fun _ => 1) (fun t _ =>
      isHomogeneous_X K (g.tag (((std U).symm w)⁻¹ t)))
  have he : eval u ∘ g.project (standard U) (mon E K) = incidence B K E := by
    funext w
    simp only [Function.comp_apply,image E hc,map_prod,eval_X,hu,← allocated_mem,incidence]
    split
    · rename_i hx
      exact prod_eq_one (fun t ht => ite_eq_left (hx ht))
    rename_i hx
    obtain ⟨t,ht,hn⟩ := not_subset.mp hx
    exact prod_eq_zero ht (ite_eq_right hn)
  rw [← he]
  exact Bridge.evaluate D _ h π u hv hh

end Boolean

end Collisions

end
end CommutingLifts
