module
public import CommutingLifts.BicumulantsMinors
public import CommutingLifts.BicumulantsNode

/-!
# Genericity and acyclicity for arbitrary nonzero color multipliers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Painted
open Restrictions MvPolynomial

variable {B C H K : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h v : ℕ} (S : Painted B C H h v)

variable {I : Type*} [Field K] [Fintype I] [Fintype B] (T : Filtered B I K)

variable (J : S.Minors T) {s : ℕ} (W : Wedge h v s) (u : C → K) (w : H → K)
open Node Coordinate

def point : C ⊕ H → Pol K s
  | .inl i => loc (W.col (S.horizontal i)) (u i)
  | .inr j => loc (W.row (S.vertical j)) (w j)

def subst : Param C H K →ₐ[K] Pol K s := aeval (S.point W u w)

theorem generic (hu : ∀ i, u i ≠ 0) (hw : ∀ j, w j ≠ 0) :
    (S.system T J W).Generic (S.subst W u w) := by
  intro q
  let φ := S.subst W u w
  apply S.good T J W ⊥ q bot_le φ {0}
    ((⊥ : Ideal (Pol K s)).primeCompl.comap φ.toRingHom.toMonoidHom) (fun _ h => h)
  · intro i j _ hn
    have he : W.col (S.horizontal i) ≠ W.col (S.horizontal j) :=
      fun h => hn ((block_iff _ _ _ _).mpr h)
    change φ (_ - _) ≠ 0
    rw [map_sub]
    simp only [φ,subst,aeval_X,point]
    exact distinguishes (hu i) (hu j) he
  · intro i j _ hn
    have he : W.row (S.vertical i) ≠ W.row (S.vertical j) :=
      fun h => hn ((block_iff _ _ _ _).mpr h)
    change φ (_ - _) ≠ 0
    rw [map_sub]
    simp only [φ,subst,aeval_X,point]
    exact distinguishes (hw i) (hw j) he

theorem cuts (hu : ∀ i, u i ≠ 0) (hw : ∀ j, w j ≠ 0) :
    (S.system T J W).Cuts (S.subst W u w) := by
  intro P hp k hk
  refine ⟨cut P,proper P k hk,fun q => ?_⟩
  let φ := S.subst W u w
  apply S.good T J W (q ⊓ cut P) q inf_le_left φ P
    (P.primeCompl.comap φ.toRingHom.toMonoidHom) (fun _ h => h)
  · intro i j he hn
    have hx : ¬cut P (W.col (S.horizontal i)) (W.col (S.horizontal j)) :=
      fun h => hn ((block_iff _ _ _ _).mpr ⟨(block_iff S.horizontal (W.split q).1 i j).mp he,h⟩)
    change φ (_ - _) ∉ P
    rw [map_sub]
    simp only [φ,subst,aeval_X,point]
    exact outside P (hu i) (hu j) hx
  · intro i j he hn
    have hy : ¬cut P (W.row (S.vertical i)) (W.row (S.vertical j)) :=
      fun h => hn ((block_iff _ _ _ _).mpr ⟨(block_iff S.vertical (W.split q).2 i j).mp he,h⟩)
    change φ (_ - _) ∉ P
    rw [map_sub]
    simp only [φ,subst,aeval_X,point]
    exact outside P (hw i) (hw j) hy

end Painted

end Bicumulants

end
end CommutingLifts
