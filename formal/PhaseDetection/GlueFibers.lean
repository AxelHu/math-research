import PhaseDetection.GlueProbe

/-!
# Splitting off the scalar coordinate

The solution space of a joined probe need not be a scalar line modulo
translations. It splits linearly as a scalar line times the (possibly
larger) kernel of the observed parameter. Every quadratic defect only
depends on the scalar coordinate.
-/

namespace PhaseDetection.Glue

open Refinement

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype I] {L : J → V →ₗ[F] F} {a : QuadraticForm F V → F}

/-- Signed evaluation on two fixed tables is linear in the quadratic form. -/
def evaluation (X Y : I → V) : QuadraticForm F V →ₗ[F] F where
  toFun Q := defect Q X Y
  map_add' Q R := by
    simp only [defect, QuadraticMap.add_apply, Finset.sum_add_distrib]
    abel
  map_smul' u Q := by
    simp only [defect, QuadraticMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_sub]

/-- Availability forces linearity even though the probe interface allows
a coefficient function to be written as an arbitrary expression. -/
theorem Probe.linear (P : Probe L I a) :
    ∃ f : QuadraticForm F V →ₗ[F] F, ∀ Q, f Q = a Q :=
  ⟨evaluation P.X P.Y, P.eval⟩

/-- A concrete linear splitting using a preimage of one. -/
theorem split_parameter {E : Type*} [AddCommGroup E] [Module F E]
    (f : E →ₗ[F] F) (hf : Function.Surjective f) :
    ∃ e : (LinearMap.ker f × F) ≃ₗ[F] E, ∀ wt, f (e wt) = wt.2 := by
  obtain ⟨v, hv⟩ := hf 1
  let go : LinearMap.ker f × F →ₗ[F] E :=
    { toFun := fun z => z.1.val + z.2 • v
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := by
        intro u a
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
          RingHom.id_apply, smul_add, smul_eq_mul, mul_smul] }
  have line (wt : LinearMap.ker f × F) : f (go wt) = wt.2 := by
    change f (wt.1.val + wt.2 • v) = _
    rw [map_add, LinearMap.mem_ker.mp wt.1.property, map_smul, hv, smul_eq_mul,
      mul_one, zero_add]
  have bij : Function.Bijective go := by
    constructor
    · rintro ⟨w, s⟩ ⟨u, t⟩ eq
      have h : s = t := (line (w,s)).symm.trans ((congrArg f eq).trans (line (u,t)))
      subst t
      have hw : w = u := Subtype.ext (add_right_cancel
        (show w.val + s • v = u.val + s • v from eq))
      rw [hw]
    · intro x
      have hx : x - f x • v ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
      exact ⟨(⟨_, hx⟩, f x), sub_add_cancel x (f x • v)⟩
  exact ⟨LinearEquiv.ofBijective go bij, line⟩

/-- A single linear parametrization works simultaneously for every form. -/
theorem Probe.parametrization (P : Probe L I a) :
    ∃ e : (LinearMap.ker P.parameter × F) ≃ₗ[F] matchingSpace L P.first P.second,
      ∀ wt, P.parameter (e wt) = wt.2 ∧
        ∀ Q, defect Q (e wt).val.1 (e wt).val.2 = a Q * wt.2^2 := by
  obtain ⟨e, he⟩ := split_parameter P.parameter P.parameter_surjective
  refine ⟨e, fun wt => ⟨he wt, fun Q => ?_⟩⟩
  rw [P.defect_eq Q (e wt), he]

end PhaseDetection.Glue
