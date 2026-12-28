module
public import CommutingLifts.CollisionsNested

/-!
# Exact restriction identities for the shifted pair and singleton polynomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


open Alternant Bridge

variable (q : T → Prop) (r : Subtype p → Prop) (hq : ∀ i, q i → p i)
    (hr : ∀ i : Subtype p, r i ↔ q i.val)
    {g} (D : g.Setting s)

omit [Fintype T] in
theorem reindex_words {A B : Type*} [Fintype A] [Fintype B] {m : ℕ}
    (e : A ≃ B) (f : (A → Fin m) → Polynomial ℤ) (k : (B → Fin m) → Polynomial ℤ)
    (he : ∀ w, f (w ∘ e) = k w) : enumerate f = enumerate k := by
  unfold enumerate
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin m))) _ _ ?_
  intro w
  change monomial (expVec (freq w)) (k w) = monomial (expVec (freq (w ∘ e))) (f (w ∘ e))
  rw [Types.frequencies,he]

include hq hr in
theorem nested (m : ℕ) : (restrict p D).llt r m = D.llt q m := by
  let e := flatten g p q r hq hr
  apply reindex_words e
  intro w
  rw [Grid.Setting.term,Grid.Setting.term,
    flat_legal g p q r hq hr,flat_count p q r hq hr D]

omit [Fintype T] [LinearOrder T] in
theorem site_sub (i : Subtype p) : ∀ j, site i.val j → p j :=
  fun _ h => (show _ = i.val from h).symm ▸ i.property

omit [Fintype T] [LinearOrder T] in
theorem site_equiv (i : Subtype p) : ∀ j : Subtype p, site i j ↔ site i.val j.val :=
  fun _ => Subtype.ext_iff

omit [Fintype T] in
theorem pair_sub (d : Edge (Subtype p)) : ∀ j, pair (forget d) j → p j := by
  intro j h
  rcases h with rfl|rfl
  · exact d.val.1.property
  · exact d.val.2.property

omit [Fintype T] in
theorem pair_equiv (d : Edge (Subtype p)) :
    ∀ j : Subtype p, pair d j ↔ pair (forget d) j.val :=
  fun _ => or_congr Subtype.ext_iff Subtype.ext_iff

def singleSites (g : Grid V C T) (p : T → Prop) (i : Subtype p) :=
  flatten g p _ _ (site_sub p i) (site_equiv p i)

def pairSites (g : Grid V C T) (p : T → Prop) (d : Edge (Subtype p)) :=
  flatten g p _ _ (pair_sub p d) (pair_equiv p d)

theorem nested_site (i : Subtype p) (m : ℕ) :
    (restrict p D).llt (site i) m = D.llt (site i.val) m :=
  nested p _ _ (site_sub p i) (site_equiv p i) D m

theorem nested_pair (d : Edge (Subtype p)) (m : ℕ) :
    (restrict p D).llt (pair d) m = D.llt (pair (forget d)) m :=
  nested p _ _ (pair_sub p d) (pair_equiv p d) D m

end Split

end Collisions

end
end CommutingLifts
