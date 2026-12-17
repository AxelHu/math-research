import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Group

/-!
Frame invariance, keeping the separate block dilations. Lower
semicontinuity alone gives one inequality on taking limits; the inverse
frame gives the other. The price need not be continuous.
-/

namespace ProductFibres

variable {G P T : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [LinearOrder T]

theorem frame_invariance (act : P → G → P)
    (one : ∀ p, act p 1 = p) (comp : ∀ p a b, act p (a*b) = act (act p a) b)
    (D : P → T) (hsc : ∀ p, LowerSemicontinuous fun a => D (act p a))
    (S : Set G) (base : ∀ a ∈ S, ∀ p, D (act p a) = D p)
    {g : G} (hg : g ∈ closure (Subgroup.closure S : Set G)) (p : P) :
    D (act p g) = D p := by
  let H : Subgroup G :=
    { carrier := {a | ∀ x, D (act x a) = D x}
      one_mem' := by intro x; rw [one]
      mul_mem' := by
        intro a b ha hb x
        rw [comp, hb, ha]
      inv_mem' := by
        intro a ha x
        simpa only [← comp, inv_mul_cancel, one] using (ha (act x a⁻¹)).symm }
  have hH : Subgroup.closure S ≤ H := (Subgroup.closure_le _).mpr base
  have hle : ∀ q : P, ∀ a ∈ closure (Subgroup.closure S : Set G),
      D (act q a) ≤ D q := by
    intro q
    exact fun _ ha => closure_minimal
      (t := (fun a => D (act q a)) ⁻¹' Set.Iic (D q))
      (fun _ hb => (hH hb q).le) ((hsc q).isClosed_preimage _) ha
  have hi : g⁻¹ ∈ closure (Subgroup.closure S : Set G) := by
    have hc : IsClosed ((fun x : G => x⁻¹) ⁻¹' closure (Subgroup.closure S : Set G)) :=
      isClosed_closure.preimage continuous_inv
    exact closure_minimal (t := (fun x : G => x⁻¹) ⁻¹' closure (Subgroup.closure S : Set G))
      (fun _ h => subset_closure ((Subgroup.closure S).inv_mem h)) hc hg
  apply le_antisymm (hle p g hg)
  simpa only [← comp, mul_inv_cancel, one] using hle (act p g) g⁻¹ hi

omit [TopologicalSpace G] [ContinuousInv G] in
/-- Comparing returns with the same continuation extracts a commutator.
No assumption on the rotation of the continuation is used. -/
theorem synchronized_difference (u v c : G) :
    (u*v*c)*(v*u*c)⁻¹ = u*v*u⁻¹*v⁻¹ := by
  group

end ProductFibres
