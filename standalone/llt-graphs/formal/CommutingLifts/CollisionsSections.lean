module
public import CommutingLifts.CollisionsSupported

/-!
# Adding the pair condition at fixed exterior words recovers the induced filtration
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


open Bridge
variable {g} (D : g.Setting s) (π : Part s) {u : T → K}

abbrev fixedSpace (D : g.Setting s) (u : T → K) (L : Type*) [LinearOrder L] [Fintype L] :=
  atMost D ⊥ u L 0

theorem sep_unique (hc : Function.Injective D.c) {x : Word V L → K}
    (hx : x ∈ fixedSpace D u L) (hz : ∀ i : Index g L, x i.val = 0) : x = 0 :=
  rows_unique D ⊥ hc (bottom_point D hc u) 0 hx (fun i _ => hz i)

/-- In a separated vector it suffices to impose the local subspace
condition with each exterior word fixed. This is exact, even on repeated
letters and in degrees where the allowed set of rows is empty. -/
theorem section_iff (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (hs : Supported p D π) (hu : RegularAt D u π) (n : ℕ) (x : Word V L → K) :
    x ∈ atMost D π u L n ↔ x ∈ fixedSpace D u L ∧
      ∀ y, sectionAt g p y x ∈ atMost (restrict p D) π (u ∘ Subtype.val) L n := by
  have hp := preserved p D π hs
  refine ⟨fun hv => ⟨levels_bot D _ hc u π n hv,section_mem p D π hc hg hp hu n hv⟩,?_⟩
  rintro ⟨hb,hy⟩
  obtain ⟨z,hz,he⟩ := rows_ext D π hc hu n x
  have hv : x - z ∈ fixedSpace D u L :=
    Submodule.sub_mem _ hb (levels_bot D _ hc u π n hz)
  have ha (w : Index g L) : (x - z) w.val = 0 := by
    let y := cut g (Outside p) w.val
    have hm : sectionAt g p y (x - z) ∈ atMost (restrict p D) π (u ∘ Subtype.val) L n := by
      rw [map_sub]
      exact Submodule.sub_mem _ (hy y) (section_mem p D π hc hg hp hu n hz y)
    have hh : sectionAt g p y (x - z) = 0 := by
      apply rows_unique _ _ (inj p D hc) (regular_restrict p D π hu) n hm
      intro i hi
      let j := sideIndex g (Outside p) w
      let k := (indices g p L).symm (i,j)
      have hk : sideIndex g p k = i := congrArg Prod.fst ((indices g p L).apply_symm_apply (i,j))
      have hle : weight D π k ≤ n := by rwa [weight_cut p D π hs,hk]
      exact sub_eq_zero.mpr (he k hle)
    have h := congrFun hh (cut g p w.val)
    change (x - z) (paste g p (cut g p w.val) (cut g (Outside p) w.val)) = 0 at h
    rwa [paste_cut] at h
  exact (sub_eq_zero.mp (sep_unique D hc hv ha)).symm ▸ hz

end Split

end Collisions

end
end CommutingLifts
