module
public import CommutingLifts.CumulantsDenominator

/-!
# Diagram-pair inversions and the sharp shift, before merging any colors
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

def matchesPair (p : Pairs C) (t : Pairs T) :=
  (g.diag p.val.1, g.diag p.val.2) = t.val

def join (k : Pairs C → ℕ) (t : Pairs T) :=
  ∑ p : Pairs C, if g.matchesPair p t then k p else 0

def diagram (K : Type*) [CommRing K] :
    MvPolynomial C K →ₐ[K] MvPolynomial T K := aeval fun c => X (g.diag c)

omit [Fintype V] [Fintype C] in
@[simp] theorem diagram_X (c : C) : g.diagram K (X c) = X (g.diag c) := aeval_X _ _

variable [Fintype T]

/-- The product after forgetting the separated offsets. -/
def blocks (K : Type*) [CommRing K] (B : Setoid T) (m : Pairs T → ℕ) :
    MvPolynomial T K :=
  ∏ t : Pairs T, factor K t ^ (if B t.val.1 t.val.2 then m t else 0)

omit [Fintype V] [Fintype C] in
theorem combine (B : Setoid T) (p : Pairs C) (n : ℕ) :
    g.diagram K (factor K p ^ (if g.together B p ∧ ¬g.inner p then n else 0)) =
      ∏ t : Pairs T, factor K t ^
        (if B t.val.1 t.val.2 then if g.matchesPair p t then n else 0 else 0) := by
  by_cases hi : g.inner p
  · have hn (t : Pairs T) : ¬g.matchesPair p t := by
      intro he
      have h₁ : g.diag p.val.1 = t.val.1 := congrArg Prod.fst he
      have h₂ : g.diag p.val.2 = t.val.2 := congrArg Prod.snd he
      exact t.property.ne (h₁.symm.trans (Eq.trans hi h₂))
    simp [hi,hn]
  let t : Pairs T := ⟨(g.diag p.val.1,g.diag p.val.2),
    lt_of_le_of_ne (g.sorted p.property.le) hi⟩
  rw [Finset.prod_eq_single_of_mem t (Finset.mem_univ _)]
  · have he : g.matchesPair p t := rfl
    rw [ite_eq_left he, map_pow]
    simp [t, factor, together, hi]
  · intro q _ hq
    have hn : ¬g.matchesPair p q := fun h => hq (Subtype.ext (Eq.symm h))
    simp [hn]

omit [Fintype V] in
theorem regroup (B : Setoid T) (k : Pairs C → ℕ) :
    g.diagram K (g.external K B k) = blocks K B (g.join k) := by
  rw [external,map_prod]
  simp only [g.combine B]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro t _
  rw [Finset.prod_pow_eq_pow_sum]
  by_cases h : B t.val.1 t.val.2 <;> simp [h,join]

variable [LinearOrder L]

def score (w : V → L) (p : Pairs C) := Fintype.card (g.Hits p w)
def inv (w : V → L) := g.join (g.score w)
def minimum := g.join g.base

omit [Fintype T] [Fintype C] in
theorem exact_internal {w : V → L} (hw : g.Valid w) {p : Pairs C} (hp : g.inner p) :
    g.score w p = g.base p := by
  have he (e : V × V) : (g.Step p e.1 e.2 ∧ w e.2 < w e.1) ↔
      (g.Step p e.1 e.2 ∧ g.level e.2 < g.level e.1) := by
    apply and_congr_right
    intro h
    have hd := g.diag_eq h hp
    exact (g.internal hw hd h.1).trans (g.internal g.canonical hd h.1).symm
  unfold score base Hits Mark
  simp only [Fintype.card_subtype,he]

omit [Fintype T] in
theorem lower {w : V → L} (hw : ∀ u v, g.Vert u v → w v < w u) (t : Pairs T) :
    g.minimum t ≤ g.inv w t := by
  apply Finset.sum_le_sum
  intro p _
  by_cases h : g.matchesPair p t
  · rw [ite_eq_left h,ite_eq_left h]
    exact (g.packing g.intact p).minimum hw
  · rw [ite_eq_right h,ite_eq_right h]

omit [Fintype T] in
theorem sharp (t : Pairs T) :
    g.Valid g.level ∧ g.inv g.level t = g.minimum t := ⟨g.canonical,rfl⟩

end Grid

end Cumulants

end
end CommutingLifts
