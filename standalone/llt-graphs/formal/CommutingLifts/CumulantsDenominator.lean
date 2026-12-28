module
public import CommutingLifts.CumulantsAlternation

/-!
# Simultaneous divisibility over all column pairs before diagram substitution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

variable [Fintype V] [Fintype C]

def together (B : Setoid T) (p : Pairs C) := B (g.diag p.val.1) (g.diag p.val.2)
def inner (p : Pairs C) := g.diag p.val.1 = g.diag p.val.2

def graph (B : Setoid T) (u v : V) := g.Attack u v ∧ B (g.tag u) (g.tag v)

omit [Fintype V] [Fintype C] in
theorem keep (B : Setoid T) {p : Pairs C} {u v : V} (h : g.Step p u v) :
    g.graph B u v ↔ g.together B p := by
  rw [graph,and_iff_right h.1,together,tag,tag]
  rcases g.options h with ⟨a,b,_⟩|⟨a,b,_⟩
  · rw [a,b]
  · rw [a,b]
    exact ⟨B.symm,B.symm⟩

omit [Fintype V] [Fintype C] in
theorem retain (B : Setoid T) {p : Pairs C} (h : g.inner p) : g.together B p := by
  unfold together
  rw [show g.diag p.val.1 = g.diag p.val.2 from h]

omit [Fintype V] [Fintype C] in
theorem diag_eq {p : Pairs C} {u v : V} (h : g.Step p u v) (hi : g.inner p) :
    g.tag u = g.tag v := by
  unfold inner at hi
  unfold tag
  rcases g.options h with ⟨a,b,_⟩|⟨a,b,_⟩ <;> rw [a,b,hi]

omit [Fintype V] [Fintype C] in
theorem graph_mono {B D : Setoid T} (h : B ≤ D) {u v : V} (hu : g.graph B u v) :
    g.graph D u v := ⟨hu.1,h hu.2⟩

def base (p : Pairs C) := Fintype.card (g.Mark p)

def denominator (K : Type*) [CommRing K] : MvPolynomial C K :=
  ∏ p : Pairs C, factor K p ^ (if g.inner p then g.base p else 0)

def external (K : Type*) [CommRing K] (B : Setoid T) (k : Pairs C → ℕ) :
    MvPolynomial C K :=
  ∏ p : Pairs C, factor K p ^ (if g.together B p ∧ ¬g.inner p then k p else 0)

variable [IsDomain K]

omit [Fintype V] [Fintype C] in
theorem separated (p q : Pairs C) (h : p ≠ q) :
    IsRelPrime (factor K p) (factor K q) := by
  apply Differences.separate _ _ _ _ p.property.ne q.property.ne
  · exact fun he => h (Subtype.ext he)
  · intro he
    have h₁ : p.val.1 = q.val.2 := congrArg Prod.fst he
    have h₂ : p.val.2 = q.val.1 := congrArg Prod.snd he
    have hp := p.property
    rw [h₁,h₂] at hp
    exact lt_asymm q.property hp

theorem regular : g.denominator K ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p _
  exact pow_ne_zero _ (sub_ne_zero.mpr fun e => p.property.ne (X_injective e))

variable [UniqueFactorizationMonoid K]

/-- The full two-stage divisor, before identification of diagrams. -/
theorem all_pairs {d E : V → V → Prop} (hd : g.Cut d) (B : Setoid T)
    (he : ∀ u v, g.graph B u v → ¬d u v → E u v)
    {f : A.Word → MvPolynomial V K} (hf : A.Spl E f) (w : A.Word) :
    g.denominator K * g.external K B g.base ∣ g.alt A f w := by
  rw [denominator,external,← Finset.prod_mul_distrib]
  simp only [← pow_add]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p _ q _ h
    exact (separated p q h).pow
  intro p _
  by_cases h : g.together B p
  · have h₀ := g.pair_divides A hd hf w p (fun u v hs =>
      he u v ((g.keep B hs).mpr h))
    by_cases hc : g.inner p <;> simpa [h,hc,base] using h₀
  · have hi : ¬g.inner p := mt (g.retain B) h
    simp [h,hi]

theorem divide {d E : V → V → Prop} (hd : g.Cut d)
    (he : ∀ u v, g.graph ⊥ u v → ¬d u v → E u v)
    {f : A.Word → MvPolynomial V K} (hf : A.Spl E f) (w : A.Word) :
    g.denominator K ∣ g.alt A f w :=
  dvd_of_mul_right_dvd (g.all_pairs A hd ⊥ he hf w)

end Grid

end Cumulants

end
end CommutingLifts
