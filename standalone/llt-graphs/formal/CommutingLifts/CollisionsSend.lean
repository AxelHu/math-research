module
public import CommutingLifts.CollisionsFullFlag

/-!
# From the simultaneous pair inequalities to inclusions over the full polynomial ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


variable {s t : ℕ} (D : g.Setting s) (E : h.Setting t)
    (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag) (x : T → K)


open Bridge Filtered MvPolynomial

section
variable {U Z : Type*} [Fintype U]

omit [Fintype T] in
theorem term_map (P : Matrix Z U K) (d : Edge T) (v : U → MvPolynomial T K) (m : T →₀ ℕ) :
    term d (P.map MvPolynomial.C *ᵥ v) m = P *ᵥ term d v m := by
  funext z
  simp only [term,Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,coeff_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,show plus K d (MvPolynomial.C (P z i)) = MvPolynomial.C (P z i) from
    (plus K d).commutes _,coeff_C_mul]

end

/-- Inclusion is tested before any variables are identified. -/
def Sends (P : Matrix (Std W) (Std V) K) (π : Part s) (ρ : Part t) :=
  Carries (P.map MvPolynomial.C) (space D (standard V) K π) (space E (standard W) K ρ)

include hc hd hg hh in
theorem by_pairs (P : Matrix (Std W) (Std V) K)
    (h0 : Carries P (ground D x) (ground E x))
    (π : Part s) (ρ : Part t)
    (H : ∀ d, joins E.c ρ d → joins D.c π d ∧ ∀ n,
      Carries P (flag D (standard V) K d n) (flag E (standard W) K d n)) :
    Sends D E P π ρ := by
  intro v hv
  obtain ⟨h1,h2⟩ := (coefficients D _ hc hg π v).mp hv
  refine (coefficients E _ hd hh ρ _).mpr ⟨?_,?_⟩
  · rw [bottom_terms E _ hd x]
    intro m
    rw [Filtered.coeff_map]
    exact h0 ((bottom_terms D _ hc x v).mp h1 m)
  · intro d hj m
    rw [term_map]
    exact (H d hj).2 _ (h2 d (H d hj).1 m)

variable {D E x}

def Alignment.reverse (A : Alignment D E x) : Alignment E D x where
  e := A.e.symm
  tag i := (A.tag (A.e.symm i)).symm.trans (congrArg h.tag (A.e.apply_symm_apply i))
  iso := ⟨A.iso.back,A.iso.forward,A.iso.inv,A.iso.fwd,A.iso.right,A.iso.left⟩
  forward := A.back
  back := A.forward

def Alignment.P (A : Alignment D E x) := A.iso.forward.mat A.e

theorem Alignment.left (A : Alignment D E x) (v : Std V → K) :
    A.reverse.P *ᵥ (A.P *ᵥ v) = v := A.iso.left v

theorem Alignment.right (A : Alignment D E x) (v : Std W → K) :
    A.P *ᵥ (A.reverse.P *ᵥ v) = v := A.iso.right v

theorem Alignment.injective (A : Alignment D E x) : Function.Injective A.P.mulVec :=
  Function.LeftInverse.injective A.left

include hc hd hg hh in
theorem Alignment.send [CharZero K] (A : Alignment D E x) (hx : Function.Injective x)
    (π : Part s) (ρ : Part t)
    (H : ∀ d, joins E.c ρ d → joins D.c π d ∧ Simple E d ∧ Later D E d) :
    Sends D E A.P π ρ := by
  apply by_pairs D E hc hd hg hh x A.P A.iso.fwd π ρ
  intro d hj
  obtain ⟨h1,h2,h3⟩ := H d hj
  exact ⟨h1,carry_pair D E hc hd hg hh x A.e A.tag A.forward A.iso.fwd hx d h2 h3⟩

end Motion

end Collisions

end
end CommutingLifts
