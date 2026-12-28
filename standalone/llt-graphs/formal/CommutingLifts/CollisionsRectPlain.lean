module
public import CommutingLifts.CollisionsRectWords
public import CommutingLifts.CollisionsSubtuple

/-!
# Forgetting inversions gives an exact product of one-piece enumerators on the same alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset MvPolynomial
open scoped Classical

namespace Rect
open Split Bridge Motion

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ} {n : ℕ}
    {i : T}

attribute [local instance high] regionEq


def forgetQ := Polynomial.evalRingHom (1 : ℤ)

theorem at_one (a : Fin n → ℕ) (P : MvPolynomial (Fin n) (Polynomial ℤ)) :
    (schurCoeff a P).eval 1 = schurCoeff a (MvPolynomial.map forgetQ P) := by
  have he : MvPolynomial.map forgetQ (vandermonde (Polynomial ℤ) n) = vandermonde ℤ n :=
    alternant_map _ _
  rw [schurCoeff,schurCoeff,← he,← map_mul,MvPolynomial.coeff_map]
  rfl

def plain (g : Grid V C T) (p : T → Prop) (n : ℕ) :=
  enumerate (fun u : g.Region p → Fin n => if g.legal u then (1 : ℤ) else 0)

variable (D : g.Setting s)

theorem ungraded (p : T → Prop) (n : ℕ) :
    MvPolynomial.map forgetQ (D.llt p n) = plain g p n := by
  rw [Grid.Setting.llt,plain,enumerate,enumerate,map_sum]
  refine sum_congr (univ_eq _ _) fun w _ => ?_
  rw [MvPolynomial.map_monomial,Grid.Setting.term]
  split <;> simp [forgetQ]

theorem ungraded_product (n : ℕ) :
    MvPolynomial.map forgetQ (Regular.character D ⊤ n) = ∏ i : T, plain g (site i) n := by
  let e : ((i : T) × g.Region (site i)) ≃ V := Equiv.sigmaFiberEquiv g.tag
  unfold plain
  rw [Alternant.product e,Regular.character,enumerate,enumerate,map_sum]
  refine sum_congr (univ_eq _ _) fun w _ => ?_
  rw [MvPolynomial.map_monomial,Grid.Setting.value]
  apply congrArg
  have hv : g.Valid w ↔ ∀ i, g.legal (g.onRegion (site i) w) := g.split_valid id w
  by_cases h : g.Valid w
  · rw [ite_eq_left h,map_pow,show forgetQ Polynomial.X = 1 by simp [forgetQ],one_pow]
    exact (prod_eq_one fun i _ => ite_eq_left ((hv.mp h) i)).symm
  · rw [ite_eq_right h,map_zero]
    obtain ⟨i,hi⟩ := not_forall.mp (mt hv.mpr h)
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem product_at_one (p : T → Prop) (n : ℕ) :
    MvPolynomial.map forgetQ (D.llt p n) = ∏ i : Subtype p, plain g (site i.val) n := by
  rw [← local_character p D ⊤ (joined_top p D),ungraded_product]
  refine prod_congr rfl fun i _ => ?_
  rw [← ungraded (restrict p D) (site i),nested_site,ungraded]

theorem pair_at_one (d : Edge T) (n : ℕ) :
    MvPolynomial.map forgetQ (D.llt (pair d) n) =
      plain g (site d.val.1) n * plain g (site d.val.2) n := by
  rw [product_at_one]
  have he : ∀ i, i ∈ ({d.val.1,d.val.2} : Finset T) ↔ pair d i := by
    intro i
    simp [pair]
  rw [← Finset.prod_subtype _ he (fun i => plain g (site i) n),
    Finset.prod_insert (by simp [d.property.ne]),Finset.prod_singleton]

end Rect

end Collisions

end
end CommutingLifts
