module
public import CommutingLifts.CollisionsLevels

/-!
# The separated space and eventual exhaustiveness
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
    [Field K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


open Filtered

theorem bot_range (hc : Function.Injective D.c) (u : T → K) (n : ℕ) :
    levels D A u ⊥ n = ((D.whole A K ⊥).map (eval u)).mulVecLin.range := by
  rw [levels,full _ _ _ (fun i => (bot_degree D A hc i).trans_le (Nat.zero_le _)),
    scalar,frame_bot]

theorem levels_bot (hc : Function.Injective D.c) (u : T → K) (π : Part s) (n : ℕ) :
    levels D A u π n ≤ levels D A u ⊥ 0 := by
  rw [bot_range D A hc]
  refine (low_range (scalar D A u π) (D.w A π) n).trans ?_
  rw [scalar,frame,Matrix.map_mul]
  rintro _ ⟨y,rfl⟩
  exact ⟨_,mulVec_mulVec y _ _⟩

theorem levels_full (hc : Function.Injective D.c) {u : T → K} {π : Part s}
    (hu : RegularAt D u π) {n : ℕ} (hn : ∀ i, D.w A π i ≤ n) :
    levels D A u π n = levels D A u ⊥ 0 := by
  apply Submodule.eq_of_le_of_finrank_eq (levels_bot D A hc u π n)
  rw [levels,full _ _ _ hn,bot_range D A hc,
    LinearMap.finrank_range_of_inj (show Function.Injective (scalar D A u π).mulVecLin
      from inject_scalar D A hc hu),
    LinearMap.finrank_range_of_inj (show Function.Injective
      ((D.whole A K ⊥).map (eval u)).mulVecLin from inject_bottom D A hc u)]

theorem eventually_full (hc : Function.Injective D.c) {u : T → K} {π : Part s}
    (hu : RegularAt D u π) :
    ∃ n, ∀ m ≥ n, levels D A u π m = levels D A u ⊥ 0 := by
  refine ⟨Finset.univ.sup (D.w A π), fun m hm => levels_full D A hc hu ?_⟩
  exact fun i => (Finset.le_sup (f := D.w A π) (Finset.mem_univ i)).trans hm

end Bridge

end Collisions

end
end CommutingLifts
