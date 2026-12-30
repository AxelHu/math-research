module
public import CommutingLifts.MatroidTestsGeneric

/-!
# Large equality partitions contain enough disjoint-source differences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions MvPolynomial Matrix Coordinate

namespace Parameters

variable {s d : ℕ} {K : Type*} [Field K]

theorem stars (p : Part s) (h : blocks p + d ≤ s+1) :
    ∃ a : Stars s d, ∀ i, p (a.val.1 i) (a.val.2 i) := by
  let roots : Set (Clr s) := Set.range (@Quotient.out _ p)
  have hc : Fintype.card ↥roots = blocks p :=
    (Fintype.card_congr (Equiv.ofInjective _ Quotient.out_injective)).symm
  have hb : d ≤ Fintype.card ↥rootsᶜ := by
    rw [Fintype.card_compl_set, hc, Fintype.card_option, Fintype.card_fin]
    omega
  let e : Fin d ↪ ↥rootsᶜ :=
    (Fin.castLEEmb hb).trans (Fintype.equivFin _).symm.toEmbedding
  let x : Fin d → Clr s := fun i => (e i).val
  let z : Fin d → Clr s := fun i => (Quotient.mk p (x i)).out
  have hinj : Function.Injective x := fun _ _ eq =>
    e.injective (Subtype.ext eq)
  have hdis (i j) : x i ≠ z j := by
    intro he
    exact (e i).prop (show x i ∈ roots from ⟨Quotient.mk p (x j), he.symm⟩)
  exact ⟨⟨(x,z),hinj,hdis⟩, fun i => p.symm (Quotient.mk_out (x i))⟩

variable (y : Clr s × Fin d → K)

def line (i : Clr s) : Pol K d := ∑ t, C (y (i,t)) * X t

theorem linear_form (i : Clr s) : (line y i).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  exact fun t _ => (isHomogeneous_X _ _).C_mul _

theorem distinct (t : Fin d) (h : Function.Injective (fun i => y (i,t))) :
    Function.Injective (line y) := by
  intro i j he
  have test (i) : eval (fun k => if k = t then (1 : K) else 0) (line y i) = y (i,t) := by
    simp [line]
  apply h
  exact (test i).symm.trans ((congrArg _ he).trans (test j))

theorem isolate (a : Stars s d) :
    (minor y a).map (C : K →+* Pol K d) *ᵥ X =
      fun i => line y (a.val.1 i) - line y (a.val.2 i) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, minor, of_apply, map_sub, sub_mul,
    Finset.sum_sub_distrib, line]

theorem pin (a : Stars s d) (h : (minor y a).det ≠ 0)
    (J : Ideal (Pol K d))
    (he : ∀ i, line y (a.val.1 i) - line y (a.val.2 i) ∈ J) (t : Fin d) :
    X t ∈ J := by
  let A : Matrix (Fin d) (Fin d) (Pol K d) :=
    (C : K →+* Pol K d).mapMatrix (minor y a)
  have hv : ∀ i, (A *ᵥ X) i ∈ J := by
    change ∀ i, ((minor y a).map (C : K →+* Pol K d) *ᵥ X) i ∈ J
    rw [isolate]
    exact he
  have ht : (A.adjugate *ᵥ (A *ᵥ X)) t ∈ J :=
    J.sum_mem (t := Finset.univ) fun i _ => J.mul_mem_left (A.adjugate t i) (hv i)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul] at ht
  have hu : IsUnit A.det := by
    rw [show A.det = C (minor y a).det from (RingHom.map_det C _).symm]
    exact (isUnit_iff_ne_zero.mpr h).map C
  exact (J.unit_mul_mem_iff_mem hu).mp ht

end Parameters

end MatroidTests

end
end CommutingLifts
