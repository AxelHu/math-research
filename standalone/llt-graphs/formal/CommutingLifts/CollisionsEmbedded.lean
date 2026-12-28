module
public import CommutingLifts.CollisionsBridge

/-!
# Reconstruction of the actual normalized spline images
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Bridge

variable {K T V C L : Type*} [LinearOrder T]
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


/-- Map into free coordinates of the completely separated object. -/
def entry (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (π : Part s) := (D.R A K).display.step π ⊥ bot_le

theorem entry_diag (hc : Function.Injective D.c) (π : Part s) (i : g.Tableau A) :
    entry D A K π i i = product D K π (power D A i) := by
  let W := (g.tableData A D.c D.b D.ok).edges K
  refine Eq.trans ((D.R A K).display.diagonal π ⊥ bot_le i (W.diff π ⊥ (W.extra i)) ?_) ?_
  · change (D.R A K).L π i i = W.diff π ⊥ W.shift *
      ((D.R A K).L ⊥ i i * W.diff π ⊥ (W.extra i))
    rw [(D.R A K).diag,(D.R A K).diag]
    exact W.ratio π ⊥ bot_le i
  · exact product_eq D A hc π (power D A i)

def axes (hc : Function.Injective D.c) (K : Type*) [CommRing K] [IsDomain K]
    [UniqueFactorizationMonoid K] (π : Part s) :
    Pairs.Display (entry D A K π)
      (fun p : Internal D.c π => entry D A K (onePair D.c p.val)) where
  difference p := delta K p.val
  power p i := power D A i p.val
  nonzero p := ((g.tableData A D.c D.b D.ok).edges K).ne p.val
  apart _ _ h := ((g.tableData A D.c D.b D.ok).edges K).separated _ _
    (fun e => h (Subtype.ext e))
  global_lower := (D.R A K).display.triangular _ _ _
  pair_lower _ := (D.R A K).display.triangular _ _ _
  global_entry := entry_diag D A hc π
  pair_entry p i := (entry_diag D A hc _ i).trans (product_pair D hc p.val _)
  factor p := ⟨_,((D.R A K).display.composition π _ ⊥ (pair_le p.property) bot_le).symm⟩

def frame (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (π : Part s) := D.whole A K ⊥ * entry D A K π

/-- The shifted image, still on every word row. -/
def space (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (π : Part s) := (frame D A K π).mulVecLin.range

theorem frame_bot : frame D A K ⊥ = D.whole A K ⊥ := by
  let _ : DecidableEq (g.Tableau A) := LinearOrder.toDecidableEq
  rw [frame,entry,(D.R A K).display.identity,Matrix.mul_one]

theorem space_bot : space D A K ⊥ = D.image A ⊥ K := by
  rw [space,frame_bot]
  rfl

theorem scale_frame (hc : Function.Injective D.c) (π : Part s) :
    D.whole A K π = product D K π D.b • frame D A K π := by
  rw [← product_eq D A hc]
  exact D.transition A π ⊥ bot_le

omit [UniqueFactorizationMonoid K] in
theorem scale_ne (π : Part s) :
    product D K π D.b ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  exact pow_ne_zero _ (sub_ne_zero.mpr fun h => e.val.property.ne (X_injective h))

theorem member (hc : Function.Injective D.c) (π : Part s) (x : A.Word → MvPolynomial T K) :
    x ∈ space D A K π ↔ product D K π D.b • x ∈ D.image A π K := by
  change (∃ y, frame D A K π *ᵥ y = x) ↔ ∃ y, D.whole A K π *ᵥ y = _
  rw [scale_frame D A hc]
  apply exists_congr
  intro y
  rw [smul_mulVec]
  exact (smul_right_injective _ (scale_ne D π)).eq_iff.symm

theorem separated (π : Part s) (x : A.Word → MvPolynomial T K) :
    x ∈ space D A K π ↔
      ∃ y, D.whole A K ⊥ *ᵥ y = x ∧ Pairs.Contains (entry D A K π) y := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(mulVec_mulVec z _ _),z,rfl⟩
  · rintro ⟨y,rfl,z,rfl⟩
    exact ⟨z,(mulVec_mulVec z _ _).symm⟩

theorem test (π : Part s) (v : g.Tableau A → MvPolynomial T K) :
    D.whole A K ⊥ *ᵥ v ∈ space D A K π ↔ Pairs.Contains (entry D A K π) v := by
  rw [separated]
  exact ⟨fun ⟨_,h,u⟩ => (D.independent A ⊥ h) ▸ u,fun h => ⟨v,rfl,h⟩⟩

/-- Actual images, for every content, with the empty intersection interpreted
inside the separated module. The factors have not been identified by color. -/
theorem intersection (hc : Function.Injective D.c) (π : Part s)
    (x : A.Word → MvPolynomial T K) :
    x ∈ space D A K π ↔ x ∈ space D A K ⊥ ∧
      ∀ e : Edge T, joins D.c π e → x ∈ space D A K (onePair D.c e) := by
  have h (v : g.Tableau A → MvPolynomial T K) :
      D.whole A K ⊥ *ᵥ v ∈ space D A K π ↔
      ∀ e : Edge T, joins D.c π e →
        D.whole A K ⊥ *ᵥ v ∈ space D A K (onePair D.c e) := by
    simp only [test,(axes D A hc K π).intersection v]
    exact ⟨fun a e he => a ⟨e,he⟩,fun a p => a p.val p.property⟩
  rw [space_bot]
  constructor
  · intro hx
    obtain ⟨y,rfl,_⟩ := (separated D A π _).mp hx
    exact ⟨⟨y,rfl⟩,(h y).mp hx⟩
  · rintro ⟨⟨y,rfl⟩,hy⟩
    exact (h y).mpr hy

end Bridge

end Collisions

end
end CommutingLifts
