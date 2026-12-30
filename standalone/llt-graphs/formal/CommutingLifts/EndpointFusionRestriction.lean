module
public import CommutingLifts.EndpointFusionInsert

/-!
# Intertwining of the selector actions after insertion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace EndpointFusion

open Finset
open scoped Classical

namespace Insert

open ExteriorAlgebra

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

/-- Congruence modulo a distinguished vector can be used in all
other slots of an exterior product containing that vector. -/
theorem wedge_congr (L M : U →ₗ[K] V) (v : V)
    (h : ∀ x, ∃ a : K, L x = M x + a • v) (w : ExteriorAlgebra K U) :
    ι K v * ExteriorAlgebra.map L w = ι K v * ExteriorAlgebra.map M w := by
  induction w using CliffordAlgebra.left_induction (0 : QuadraticForm K U) with
  | algebraMap r => simp only [AlgHom.commutes]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, mul_add]
  | ι_mul w u ih =>
    obtain ⟨a, ha⟩ := h u
    change ι K v * ExteriorAlgebra.map L (ι K u * w) =
      ι K v * ExteriorAlgebra.map M (ι K u * w)
    have hsw : ι K v * ι K (M u) = -(ι K (M u) * ι K v) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap v (M u))
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι, ha, map_add, map_smul, ← mul_assoc,
      mul_add, mul_smul_comm, ι_sq_zero, smul_zero, add_zero, ← mul_assoc,
      hsw, neg_mul, mul_assoc, ih, neg_mul, mul_assoc]

theorem intertwines (k : ℕ) (s : U →ₗ[K] V) (v : V)
    (L : V →ₗ[K] V) (M : U →ₗ[K] U) (hv : L v = v)
    (h : ∀ x, ∃ a : K, L (s x) = s (M x) + a • v) (w : ⋀[K]^k U) :
    exteriorPower.map (k+1) L (push k s v w) =
      push k s v (exteriorPower.map k M w) := by
  apply Subtype.ext
  rw [exteriorPower.coe_map, push_coe, map_mul, map_apply_ι, hv, push_coe,
    exteriorPower.coe_map, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    map_comp_map, map_comp_map]
  exact wedge_congr _ _ v h w.val

end Insert

end EndpointFusion

end
end CommutingLifts
