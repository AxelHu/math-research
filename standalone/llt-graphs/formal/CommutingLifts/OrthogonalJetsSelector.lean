module
public import CommutingLifts.OrthogonalJetsExterior
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Exterior action by a pencil and generation from the Krylov vector
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrthogonalJets

open Finset
open scoped Classical

namespace Krylov

open Module exteriorPower

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {k r : ℕ}

theorem pencil (A : M →ₗ[K] M) (v : ℕ → M) (hv : ∀ i, A (v i) = v (i+1))
    (m : Fin k → ℕ) (z : K) :
    exteriorPower.map k (LinearMap.id + z • A) (wedge v m) =
      ∑ T : Finset (Fin k), z^T.card • wedge v (step m T) := by
  rw [wedge, map_apply_ιMulti]
  let F := (ιMulti K k (M := M)).toMultilinearMap
  have h : (⇑(LinearMap.id + z • A : M →ₗ[K] M) ∘ (v ∘ m)) =
      (fun i => z • v (m i + 1)) + (v ∘ m) := by
    ext i
    simp [hv, add_comm]
  rw [h]
  change F _ = _
  rw [F.map_add_univ]
  apply sum_congr rfl
  intro T _
  have hT : T.piecewise (fun i => z • v (m i + 1)) (v ∘ m) =
      T.piecewise (fun i => z • (v ∘ step m T) i) (v ∘ step m T) := by
    ext i
    by_cases hi : i ∈ T <;> simp [Finset.piecewise, step, hi]
  rw [hT, F.map_piecewise_smul (fun _ => z)]
  simp [F, wedge]

variable [Infinite K]

theorem extract {E : Type*} [AddCommGroup E] [Module K E]
    (P : Submodule K E) (v : Finset (Fin k) → E)
    (h : ∀ z : K, ∑ T : Finset (Fin k), z^T.card • v T ∈ P)
    (l : ℕ) : ∑ T ∈ powersetCard l univ, v T ∈ P := by
  by_contra hn
  obtain ⟨u, hu, hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have hz : ∑ T : Finset (Fin k), Polynomial.C (u (v T)) * Polynomial.X^T.card = 0 := by
    apply Polynomial.funext
    intro z
    have he := LinearMap.mem_ker.mp (hk (h z))
    simp only [map_sum, map_smul, smul_eq_mul] at he
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← he]
    apply sum_congr rfl
    intro T _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_comm]
  have hc := congrArg (fun p : Polynomial K => p.coeff l) hz
  have heq : powersetCard l (univ : Finset (Fin k)) =
      univ.filter (fun T => l = T.card) := by
    ext
    simp [mem_powersetCard, eq_comm]
  apply hu
  rw [map_sum, heq, sum_filter]
  simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] using hc

/-- For a cyclic endomorphism over an infinite field, stability under the pencil
on the exterior power and one vector suffice. -/
theorem pencil_cyclic (A : M →ₗ[K] M) (b : Basis (Fin r) K M) (w : M)
    (hb : ∀ i : Fin r, b i = (A^i.val) w) (P : Submodule K (⋀[K]^k M))
    (h₀ : ιMulti K k (fun i => (A^i.val) w) ∈ P)
    (hstable : ∀ (z : K) u, u ∈ P → exteriorPower.map k (LinearMap.id + z • A) u ∈ P) :
    P = ⊤ := by
  let v := fun i : ℕ => (A^i) w
  have hv : ∀ i, A (v i) = v (i+1) := by
    intro i
    simp [v, pow_succ']
  apply exterior_cyclic b v hb P h₀
  intro m hm l
  apply extract P (fun T => wedge v (step m T)) _ l
  intro z
  rw [← pencil _ _ hv]
  exact hstable z _ hm

end Krylov

end OrthogonalJets

end
end CommutingLifts
