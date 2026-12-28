module
public import CommutingLifts.CumulantsRegion

/-!
# The original LLT polynomial on each block and multiplication over blocks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Finset Equiv Stock Blocks Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType
variable {T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype V] [Fintype C] [Fintype T] (g : Grid V C T) {s n : ℕ}

namespace Setting
variable {g} (D : g.Setting s)

def count {p : T → Prop} (u : g.Region p → L) :=
  ∑ z : Pairs (Subtype p), (g.localInv u z - D.b (Blocks.forget z))

def term {p : T → Prop} (u : g.Region p → Fin n) : ℤ[X] :=
  if g.legal u then X^(D.count u) else 0

/-- The shifted LLT polynomial on exactly the components in p. -/
def llt (p : T → Prop) (n : ℕ) : MvPolynomial (Fin n) ℤ[X] :=
  enumerate (fun u : g.Region p → Fin n => D.term u)

def inBlock (π : Part s) (j : Quotient π) (t : T) := block D.c π t = j

def total (π : Part s) (u : V → L) :=
  ∑ z : Pairs T, if π (D.c z.val.1) (D.c z.val.2) then g.attacks u z - D.b z else 0

def value (π : Part s) (u : V → Fin n) : ℤ[X] :=
  if g.Valid u then X^(D.total π u) else 0

def rawLLT (n : ℕ) : MvPolynomial (Fin n) ℤ[X] :=
  ∑ π : Part s, Series.mu π • ∏ j : Quotient π, D.llt (D.inBlock π j) n

theorem sum_count (π : Part s) (u : V → L) :
    (∑ j, D.count (g.onRegion (D.inBlock π j) u)) = D.total π u := by
  refine Eq.trans ?_ (Blocks.partition D.c π (fun z => g.attacks u z - D.b z))
  refine sum_congr rfl fun j _ => ?_
  unfold count
  refine sum_congr (univ_eq _ _) fun z _ => ?_
  exact congrArg (· - D.b (Blocks.forget z)) (g.localInv_eq u z)

theorem product_value (π : Part s) (u : V → Fin n) :
    (∏ j, D.term (g.onRegion (D.inBlock π j) u)) = D.value π u := by
  have hv : g.Valid u ↔ ∀ j, g.legal (g.onRegion (D.inBlock π j) u) :=
    g.split_valid (block D.c π) u
  by_cases h : g.Valid u
  · rw [value,ite_eq_left h,← sum_count,← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun j _ => ite_eq_left (hv.mp h j)
  rw [value,ite_eq_right h]
  have hn := mt hv.mpr h
  obtain ⟨j,hj⟩ := not_forall.mp hn
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem products (π : Part s) (n : ℕ) :
    (∏ j, D.llt (D.inBlock π j) n) =
      enumerate (fun u : V → Fin n => D.value π u) := by
  let e : ((j : Quotient π) × g.Region (D.inBlock π j)) ≃ V :=
    Equiv.sigmaFiberEquiv (fun x => block D.c π (g.tag x))
  unfold llt
  rw [Alternant.product e]
  exact congrArg enumerate (funext (D.product_value π))

end Setting
end Grid

end Cumulants

end
end CommutingLifts
