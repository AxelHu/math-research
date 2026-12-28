module
public import CommutingLifts.CollisionsTransport

/-!
# Alternating ranks detect every nonzero representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Virtual Cumulants.Alternant Module Equiv Finset
open scoped Classical
namespace Types

variable {V K A B M Z : Type*} [Fintype V] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M] [AddCommGroup Z] [Module K Z]
    [Module.Finite K A] [Module.Finite K B] [Module.Finite K M] [Module.Finite K Z]
    {ρ : Perm V →* Module.End K A} {τ : Perm V →* Module.End K B}
    {μ : Perm V →* Module.End K M} {ζ : Perm V →* Module.End K Z}
    {n : ℕ} {a : Fin n → ℕ}


theorem present {R : Type*} [CommRing R] (f : (V → Fin n) → R)
    (h : ∀ (u : V → Fin n) (σ : Perm V), f (u ∘ σ) = f u) :
    ∃ w, collect w = f := by
  let Q := Set.range (fun u : V → Fin n => freq u)
  let r (u : V → Fin n) : Q := ⟨freq u,u,rfl⟩
  let t (a : Q) := a.property.choose
  have ht (a : Q) : freq (t a) = a.val := a.property.choose_spec
  let w (u : V → Fin n) := if u = t (r u) then f u else 0
  refine ⟨w,funext fun u => ?_⟩
  rw [← fiber_sum w (fun z => freq z = freq u) u (fun _ => Iff.rfl)]
  rw [sum_eq_single_of_mem (t (r u)) (mem_univ _)]
  · have he : freq (t (r u)) = freq u := ht _
    have hr : r (t (r u)) = r u := Subtype.ext he
    obtain ⟨σ,hσ⟩ := same _ _ he.symm
    unfold w
    rw [ite_eq_left he,hr,ite_eq_left rfl,← hσ,h]
  · intro v _ hv
    split
    · rename_i he
      have hr : r v = r u := Subtype.ext he
      unfold w
      rw [hr,ite_eq_right hv]
    · rfl

variable (ρ : Perm V →* Module.End K A)

omit [Module.Finite K A] in
theorem characteristic (n : ℕ) :
    ∃ F : MvPolynomial (Fin n) ℤ, Alternant.Symmetric F ∧
      (∀ a, schurCoeff a F = score ρ a) ∧
      (∀ u, F.coeff (expVec (freq u)) = Alternant.rank ρ (n := n) u) ∧
      ∀ a, (∑ i, a i) ≠ Fintype.card V → F.coeff (expVec a) = 0 := by
  obtain ⟨w,hw⟩ := present (Alternant.rank ρ (n := n)) (rank_perm ρ)
  refine ⟨enumerate w,symmetric w ?_,fun a => ?_,fun u => ?_,outside w⟩
  · rw [hw]
    exact fun σ u => rank_relabel ρ u σ
  · rw [coefficient,hw]
    rfl
  · rw [coeff_inventory,hw]

/-- A nonzero representation always has a positive test on any
alphabet large enough to distinguish all positions. -/
theorem detect [CharZero K] [Nontrivial A] (hn : Fintype.card V ≤ n) :
    ∃ a : Fin n → ℕ, Antitone a ∧ 0 < score ρ a := by
  obtain ⟨F,hF,hc,he,_⟩ := characteristic ρ n
  by_contra! h
  have ht : F = 0 := by
    refine (schur_expansion hF).trans (sum_eq_zero ?_)
    intro a ha
    have ha' := (mem_filter.mp ha).2
    rw [hc,le_antisymm (h a ha') (positive ρ ha'),map_zero,zero_mul]
  let e := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hn)
  have hx := he e
  rw [ht,AddMonoidAlgebra.coeff_zero,rank_distinct ρ e e.injective] at hx
  exact (Nat.cast_pos.mpr (Module.finrank_pos (R := K) (M := A)) : (0 : ℤ) < _).ne hx

end Types

end Collisions

end
end CommutingLifts
