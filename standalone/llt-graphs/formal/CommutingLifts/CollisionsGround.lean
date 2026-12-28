module
public import CommutingLifts.CollisionsConst

/-!
# Ordinary and difference coefficients of a separated vector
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

theorem constant_frame (hc : Function.Injective D.c) (u : T → K) :
    ((D.whole A K ⊥).map (eval u)).map MvPolynomial.C = D.whole A K ⊥ := by
  apply Matrix.ext
  intro w i
  rw [Matrix.map_apply,Matrix.map_apply,constant (bot_homogeneous D A hc w i),eval_C]

theorem bottom_terms (hc : Function.Injective D.c) (u : T → K) (x : A.Word → MvPolynomial T K) :
    x ∈ space D A K ⊥ ↔ ∀ m, rowCoeff x m ∈ levels D A u ⊥ 0 := by
  have he := constant_image ((D.whole A K ⊥).map (eval u)) x
  rw [constant_frame D A hc] at he
  rw [bot_range D A hc,space_bot]
  exact he

theorem root_terms (hc : Function.Injective D.c) (u : T → K)
    {x : A.Word → MvPolynomial T K} (hx : x ∈ space D A K ⊥) (e : Edge T) (m : T →₀ ℕ) :
    term e x m ∈ levels D A u ⊥ 0 := by
  apply (bottom_terms D A hc u (plus K e ∘ x)).mp _ m
  rw [space_bot] at hx ⊢
  obtain ⟨v,rfl⟩ := hx
  have he : (D.whole A K ⊥).map (plus K e) = D.whole A K ⊥ :=
    Matrix.ext fun w i => fix_constant (bot_homogeneous D A (K := K) hc w i) (plus K e)
  refine ⟨plus K e ∘ v,?_⟩
  funext w
  change (D.whole A K ⊥ *ᵥ _) w = plus K e ((D.whole A K ⊥ *ᵥ v) w)
  exact ((congrArg (fun M : Matrix A.Word (g.Tableau A) (MvPolynomial T K) =>
    (M *ᵥ (plus K e ∘ v)) w) he).symm.trans
    ((plus K e).toRingHom.map_mulVec (D.whole A K ⊥) v w).symm)

end Bridge

end Collisions

end
end CommutingLifts
