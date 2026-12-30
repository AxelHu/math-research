module
public import CommutingLifts.PlaneTriple

/-!
# Extension of determinantal ideal bounds along spans
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {M : Type*} [AddCommMonoid M] [Module R M]

theorem extend_rows {S : Set M} (φ : M →ₗ[R] (κ → R)) {I : Ideal R}
    (h : ∀ V : κ → M, (∀ i, V i ∈ S) → (Matrix.of fun i => φ (V i)).det ∈ I)
    (V : κ → M) (hv : ∀ i, V i ∈ Submodule.span R S) :
    (Matrix.of fun i => φ (V i)).det ∈ I := by
  let F := (Matrix.detRowAlternating.compLinearMap φ).toMultilinearMap
  have aux (s : Finset κ) (W : κ → M)
      (hw : ∀ i, W i ∈ Submodule.span R S) (hs : ∀ i, i ∉ s → W i ∈ S) :
      F W ∈ I := by
    induction s using Finset.induction_on generalizing W with
    | empty => exact h W (fun i => hs i (Finset.notMem_empty _))
    | @insert j s hj ih =>
      have step (v : M) (hh : v ∈ Submodule.span R S) : F (Function.update W j v) ∈ I := by
        induction hh using Submodule.span_induction with
        | mem x hx =>
          apply ih
          · intro i
            by_cases he : i = j
            · subst i
              rw [Function.update_self]
              exact Submodule.subset_span hx
            · rw [Function.update_of_ne he]; exact hw i
          · intro i hi
            by_cases he : i = j
            · subst i; rwa [Function.update_self]
            · rw [Function.update_of_ne he]; exact hs i (by simp [he, hi])
        | zero => rw [F.map_update_zero]; exact I.zero_mem
        | add _ _ _ _ h₁ h₂ =>
          rw [F.map_update_add]
          exact I.add_mem h₁ h₂
        | smul a _ _ h₁ =>
          rw [F.map_update_smul]
          exact I.smul_mem _ h₁
      simpa only [Function.update_eq_self] using step (W j) (hw j)
  exact aux Finset.univ V hv (by simp)

theorem extend_cols {S : Set M} (φ : M →ₗ[R] (κ → R)) {I : Ideal R}
    (h : ∀ V : κ → M, (∀ j, V j ∈ S) → (Matrix.of fun i j => φ (V j) i).det ∈ I)
    (V : κ → M) (hv : ∀ i, V i ∈ Submodule.span R S) :
    (Matrix.of fun i j => φ (V j) i).det ∈ I := by
  rw [← Matrix.det_transpose]
  apply extend_rows φ _ V hv
  intro W hw
  rw [← Matrix.det_transpose]
  exact h W hw

theorem dual_entry_span (f : Matrix ι ι R →ₗ[R] R) :
    f ∈ Submodule.span R (Set.range fun p : ι × ι => entryLinearMap R R p.1 p.2) := by
  have hf : f = ∑ i, ∑ j, f (Matrix.single i j 1) • entryLinearMap R R i j := by
    apply LinearMap.ext
    intro x
    calc
      f x = f (∑ i, ∑ j, Matrix.single i j (x i j)) := congrArg f (matrix_eq_sum_single x)
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, entryLinearMap_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have he : Matrix.single i j (x i j) = x i j • Matrix.single i j (1 : R) := by
          rw [Matrix.smul_single, smul_eq_mul, mul_one]
        rw [he, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hf]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j), rfl⟩)

theorem dual_rows (V : κ → Matrix ι ι R) {I : Ideal R}
    (h : ∀ (u v : κ → ι), (columns u v V).det ∈ I)
    (f : κ → (Matrix ι ι R →ₗ[R] R)) :
    (Matrix.of fun i j => f i (V j)).det ∈ I := by
  let φ : (Matrix ι ι R →ₗ[R] R) →ₗ[R] (κ → R) := LinearMap.pi fun i => LinearMap.applyₗ (V i)
  apply extend_rows φ _ f (fun i => dual_entry_span (f i))
  intro W hw
  choose p hp using hw
  have he : W = fun i => entryLinearMap R R (p i).1 (p i).2 := funext fun i => (hp i).symm
  rw [he]
  exact h (fun i => (p i).1) (fun i => (p i).2)

end Plane

end
end CommutingLifts
