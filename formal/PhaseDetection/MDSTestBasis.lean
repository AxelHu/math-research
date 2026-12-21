import PhaseDetection.MDSExchange
import PhaseDetection.MDSEdges
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A basis of three-row detectors

From the exchanges at any fixed anchor and fixed reference frame, choose
exactly (d-1 choose 2) independent defects. These give linear coordinates
on the quotient by the local forms. The choices can be made before the
quadratic form is known.
-/

namespace PhaseDetection.MDS

open Glue Refinement Submodule
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J}

/-- Select a separating subfamily of exactly the dimension of the domain. -/
theorem select_coordinates {A E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (f : A → E →ₗ[F] F)
    (sep : ∀ x, (∀ i, f i x = 0) → x = 0)
    {n : ℕ} (hn : Module.finrank F E = n) :
    ∃ pick : Fin n → A, Function.Injective pick ∧
      ∀ x, (∀ i, f (pick i) x = 0) → x = 0 := by
  have top : span F (Set.range f) = ⊤ := by
    apply top_unique
    intro l _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    rw [LinearMap.mem_ker, sep x (fun i => (Submodule.mem_iInf _).mp hx i), map_zero]
  obtain ⟨K, g, hg, hs, hi⟩ := exists_linearIndependent' F f
  haveI : Finite K := hi.finite
  letI := Fintype.ofFinite K
  have size : Fintype.card K = n := by
    rw [← finrank_span_eq_card hi, hs, top, finrank_top]
    exact Subspace.dual_finrank_eq.trans hn
  let e := Fintype.equivFinOfCardEq size
  refine ⟨g ∘ e.symm, hg.comp e.symm.injective, fun x hx => sep x ?_⟩
  intro a
  let ev : (E →ₗ[F] F) →ₗ[F] F := LinearMap.applyₗ x
  have le : span F (Set.range (f ∘ g)) ≤ LinearMap.ker ev := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f (g i) x = 0
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hx (e i)
  rw [hs, top] at le
  exact le (show f a ∈ (⊤ : Submodule F (E →ₗ[F] F)) from Submodule.mem_top)

variable [Fintype J]

/-- Each polar difference descends to the quotient of quadratic forms. -/
def Frame.measure (P R : Frame L d j) :
    (QuadraticForm F V ⧸ squareSpace L) →ₗ[F] F :=
  (squareSpace L).liftQ (evaluation (P.input R 1 1) (R.input P 1 1))
    (fun _ hq => invisible_of_mem_squareSpace hq 3 3 le_rfl _ _ _ (P.matched R 1 1))

theorem Frame.measure_apply (P R : Frame L d j) (Q : QuadraticForm F V) :
    P.measure R ((squareSpace L).mkQ Q) = P.delta R Q := by
  change defect Q (P.input R 1 1) (R.input P 1 1) = _
  rw [P.response, one_mul, mul_one]

/-- A fixed list of actual single exchanges with the smallest possible
size for injectivity of their linear responses on the quotient. -/
theorem Frame.test_basis (P : Frame L d j) (h : Full L d) (hF : ringChar F ≠ 2) :
    ∃ pick : Fin ((d-1).choose 2) → Frame L d j, Function.Injective pick ∧
      (∀ i, P.Exchange (pick i)) ∧
      ∀ Q : QuadraticForm F V, Q ∈ squareSpace L ↔ ∀ i, P.delta (pick i) Q = 0 := by
  obtain ⟨_, _, ⟨e⟩⟩ := h.quadratic_coordinates hF
  haveI : Module.Finite F (QuadraticForm F V) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  let f := fun R : {R // P.Exchange R} => P.measure R.val
  have sep (z : QuadraticForm F V ⧸ squareSpace L) (hz : ∀ i, f i z = 0) : z = 0 := by
    obtain ⟨Q, rfl⟩ := (squareSpace L).mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply P.squareSpace_of_exchanges h hF
    intro R hr
    rw [← P.measure_apply]
    exact hz ⟨R,hr⟩
  obtain ⟨pick, hp, hs⟩ := select_coordinates f sep (h.finrank_hidden_quotient hF)
  refine ⟨Subtype.val ∘ pick, Subtype.val_injective.comp hp, fun i => (pick i).property,
    fun Q => ?_⟩
  constructor
  · intro hq i
    have eq : (squareSpace L).mkQ Q = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hq
    rw [← P.measure_apply, eq, map_zero]
  · intro tests
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply hs
    intro i
    change P.measure (pick i).val ((squareSpace L).mkQ Q) = 0
    rw [P.measure_apply]
    exact tests i

end PhaseDetection.MDS
