module

public import CommutingLifts.RibbonFiltrationRows

/-!
# Passing to the span of the parametrization

A slot multilinear map can take values in a space much bigger than
the span of its values on repeated rows. The individual slot terms
need not belong to this span, but the coefficient sums do. This gives
the jet theorem's interchange assertion in the smaller tensor square,
as well as the exhaustion of that tensor square at order n.

Identifying the span of repeated rows with the usual image of the
symmetric tensors requires the separate polarization step in the paper.
-/

@[expose] public section

namespace CommutingLifts.RibbonFiltration
noncomputable section

open Polynomial Finset
open scoped Classical



open TensorProduct
open scoped TensorProduct

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V]


variable {n : ℕ} {v : W → V} {c : W → W → ℕ → V}

/-- Taking all orders recovers every tensor when the values span. -/
theorem exhaustive (h : Expansion K v c n) (hv : Submodule.span K (Set.range v) = ⊤) :
    jets K v c n (n+1) = ⊤ := by
  rw [← top_le_iff, ← map₂_mk_top_top_eq_top, ← hv, Submodule.map₂_span_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  have hy := h x (y-x) 1
  rw [one_smul, add_sub_cancel] at hy
  change v x ⊗ₜ[K] v y ∈ jets K v c n (n+1)
  rw [hy, tmul_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [tmul_smul]
  exact Submodule.smul_mem _ _ (jet_mem x (y-x) (Nat.le_of_lt_succ (mem_range.mp hi))
    (mem_range.mp hi))

/-- Span of the values of v, in the given target space. -/
def generated (K : Type*) [Field K] [Module K V] (v : W → V) :=
  Submodule.span K (Set.range v)

/-- Corestriction of v to that span. -/
def vector (K : Type*) [Field K] [Module K V] (v : W → V) (x : W) : generated K v :=
  ⟨v x, Submodule.subset_span ⟨x,rfl⟩⟩

omit [AddCommGroup W] [Module K W] in
theorem vector_span (K : Type*) [Field K] [Module K V] (v : W → V) :
    Submodule.span K (Set.range (vector K v)) = ⊤ := by
  apply Submodule.map_injective_of_injective (generated K v).subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
  rfl

variable [Infinite K] (h : Expansion K v c n)

include h in
theorem coeff_mem (x z : W) {i : ℕ} (hi : i ≤ n) : c x z i ∈ generated K v := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro L hL
  have he : observe n (fun j => L (c x z j)) = 0 := by
    apply Polynomial.funext
    intro a
    have ha := (Submodule.mem_dualAnnihilator L).mp hL (v (x+a • z))
      (Submodule.subset_span ⟨x+a • z,rfl⟩)
    rw [observe_eval, eval_zero]
    rw [h x z a] at ha
    simpa only [map_sum,map_smul,smul_eq_mul] using ha
  rw [← observe_coeff n (fun j => L (c x z j)) hi, he, coeff_zero]

/-- Coefficient in the generated space, extended by zero beyond degree n. -/
def inside (h : Expansion K v c n) (x z : W) (i : ℕ) : generated K v :=
  if hi : i ≤ n then ⟨c x z i, coeff_mem h x z hi⟩ else 0

theorem inside_expansion : Expansion K (vector K v) (inside h) n := by
  intro x z a
  apply (generated K v).subtype_injective
  rw [map_sum]
  change v (x+a • z) = _
  rw [h x z a]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, inside, dite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  rfl


variable {I A : Type*} [Fintype I] (row : I → A) (P : MultilinearMap (RingHom.id K) (fun _ : I => W) V)


theorem row_generated_exhaustive :
    jets K (vector K (repeated row P)) (inside (row_expansion row P)) (Fintype.card I)
      (Fintype.card I + 1) = ⊤ :=
  exhaustive (inside_expansion (row_expansion row P)) (vector_span _ _)

theorem row_generated_sign (k : ℕ) :
    swapGrade (inside_expansion (row_expansion row P)) k = (-1 : K)^k • 1 :=
  graded_sign (inside_expansion (row_expansion row P)) k

end
end CommutingLifts.RibbonFiltration
