module

public import FourLower.Bias

@[expose] public section

/-!
# Local corrections and the lower bound

A local change by four phases preserves the complete feasible set of
complex correlations. The target itself may be an arbitrary function,
in particular a phase multiplied by a probability density.
-/

noncomputable section

namespace FourLower

open Finset FourAnalysis FourGame
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W] {q Q : X → ℂ}

def UnitValued {V : Type*} (f : V → ℂ) : Prop := ∀ v, ‖f v‖ = 1

theorem UnitValued.conj {V : Type*} {f : V → ℂ} (h : UnitValued f) :
    UnitValued (fun x => conj (f x)) := fun x => (Complex.norm_conj _).trans (h x)

theorem UnitValued.bounded {V : Type*} {f : V → ℂ} (h : UnitValued f) :
    Bounded f := fun x => (h x).le

def LocalEq (A B R S : X →+ W) (q Q : X → ℂ) : Prop :=
  ∃ a b r s : W → ℂ, UnitValued a ∧ UnitValued b ∧ UnitValued r ∧ UnitValued s ∧
    ∀ x, Q x = q x * (a (A x) * (b (B x) * (r (R x) * s (S x))))

variable {A B R S : X →+ W}

namespace LocalEq

theorem symm (e : LocalEq A B R S q Q) : LocalEq A B R S Q q := by
  obtain ⟨a,b,r,s,ha,hb,hr,hs,he⟩ := e
  refine ⟨_,_,_,_,ha.conj,hb.conj,hr.conj,hs.conj,fun x => ?_⟩
  rw [he, mul_assoc, ← map_mul, ← map_mul, ← map_mul]
  rw [unit_mul_conj (by simp only [norm_mul,ha _,hb _,hr _,hs _,one_mul]),mul_one]

theorem weight (e : LocalEq A B R S q Q) (w : X → ℂ) :
    LocalEq A B R S (fun x => w x * q x) (fun x => w x * Q x) := by
  obtain ⟨a,b,r,s,ha,hb,hr,hs,he⟩ := e
  exact ⟨a,b,r,s,ha,hb,hr,hs,fun x => by simp only [he,mul_assoc]⟩

theorem transfer [Fintype X] (e : LocalEq A B R S q Q) :
    values A B R S Q Bounded ⊆ values A B R S q Bounded := by
  obtain ⟨a,b,r,s,ha,hb,hr,hs,he⟩ := e
  rintro _ ⟨a',b',r',s',ha',hb',hr',hs',rfl⟩
  exact ⟨a*a',b*b',r*r',s*s',ha.bounded.mul ha',hb.bounded.mul hb',
    hr.bounded.mul hr',hs.bounded.mul hs',(bias_absorb he).symm⟩

theorem invariant [Fintype X] (e : LocalEq A B R S q Q) :
    complexBias A B R S q = complexBias A B R S Q :=
  congrArg sSup (Set.Subset.antisymm e.symm.transfer e.transfer)

end LocalEq

theorem phase_equivalent {G : Type*} [AddCommGroup G] {T : Table G} (P : T.Phases) :
    LocalEq (T.read 0) (T.read 1) (T.read 2) (T.read 3) (cis ∘ P.q) (cis ∘ P.target) := by
  refine ⟨cis ∘ P.a 0,cis ∘ P.a 1,cis ∘ P.a 2,cis ∘ P.a 3,fun _ => cis_norm _,
    fun _ => cis_norm _,fun _ => cis_norm _,fun _ => cis_norm _,?_⟩
  intro x
  simp only [Function.comp_apply,P.factor,Fin.prod_univ_four,mul_assoc]

variable [Fintype X] [Fintype W]

theorem corrected_lower (h : Coordinates R S) (hq : Quadratic q)
    (e : LocalEq A B R S q Q) (hs : Signs Q)
    {p t : W → ℂ} (hp : Quadratic p) (ht : Quadratic t)
    (F : Pairing W)
    (he : ∀ x y, polar (quadratic_twist A B hq hp ht) (h.lift x) (h.symm.lift y) =
      -F x y) :
    Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹) ≤ complexBias A B R S Q ∧
    Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹) / 8 ≤ signBias A B R S Q := by
  obtain ⟨r,s,hr,hs',ho⟩ := attain_twist h A B hq hp ht F he
  have hi := (ho.symm.le.trans
    (le_complex A B R S q hp.bounded ht.bounded hr.bounded hs'.bounded)).trans_eq e.invariant
  exact ⟨hi,(div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by
    rw [mul_comm]
    exact hi.trans (complex_le_eight A B R S Q hs.real))⟩

end FourLower
