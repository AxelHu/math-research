module
public import CommutingLifts.CollisionsFlag

/-!
# Faithful scalar evaluation and the cumulative degree filtration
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


theorem faithful (hc : Function.Injective D.c) (π : Part s) :
    Function.Injective (frame D A K π).mulVec := by
  let _ : DecidableEq (g.Tableau A) := LinearOrder.toDecidableEq
  intro x y h
  rw [frame,← mulVec_mulVec,← mulVec_mulVec] at h
  exact Matrix.mulVec_injective_of_det_ne_zero (axes D A hc K π).full_rank
    (D.independent A ⊥ h)

theorem homogeneous (hc : Function.Injective D.c) (π : Part s) :
    Degree.Graded 0 (D.w A π) (frame D A K π) := by
  intro i j
  rw [zero_add]
  exact frame_degree D A hc π i j

/-- A homogeneous vector of degree n can use only generators of degree
at most n, even after singular evaluation. -/
theorem evaluate (hc : Function.Injective D.c) (π : Part s) (u : T → K)
    {x : A.Word → MvPolynomial T K} (hx : x ∈ space D A K π)
    {n : ℕ} (hn : ∀ i, (x i).IsHomogeneous n) :
    eval u ∘ x ∈ levels D A u π n := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨eval u ∘ y,?_,funext fun i => ((eval u).map_mulVec _ y i).symm⟩
  intro i hi
  have hy := Degree.coordinates (homogeneous D A (K := K) hc π)
    (faithful D A hc π) (n := n) (x := y)
    (fun w => by rw [zero_add]; exact hn w) i
  rw [Degree.slice,ite_eq_right hi.not_ge,LinearMap.zero_apply] at hy
  exact (congrArg (eval u) hy.symm).trans (map_zero _)

def RegularAt (u : T → K) (π : Part s) :=
  ∀ e : Edge T, joins D.c π e → u e.val.1 ≠ u e.val.2

omit [Fintype T] [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem bottom_point (hc : Function.Injective D.c) (u : T → K) : RegularAt D u ⊥ :=
  fun e h => (e.property.ne (hc h)).elim

omit [Fintype T] [UniqueFactorizationMonoid K] in
theorem pair_point (hc : Function.Injective D.c) (e : Edge T) :
    RegularAt D (point K e) (onePair D.c e) := by
  intro f h
  obtain rfl := (unique_pair hc e f).mp h
  simp [point,f.property.ne.symm]

omit [Fintype T] [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem generic_point {u : T → K} (hc : Function.Injective u) (π : Part s) :
    RegularAt D (u : T → K) π := fun e _ h => e.property.ne (hc h)

theorem inject_bottom (hc : Function.Injective D.c) (u : T → K) :
    Function.Injective ((D.whole A K ⊥).map (eval u)).mulVec := by
  let P := D.whole A K ⊥
  have he : (P.map (eval u)).map MvPolynomial.C = P := by
    apply Matrix.ext
    intro i j
    have h := constant (bot_homogeneous D A (K := K) hc i j)
    change MvPolynomial.C (eval u (D.whole A K ⊥ i j)) = D.whole A K ⊥ i j
    rw [h,eval_C]
  intro x y hxy
  have h : MvPolynomial.C ∘ x = MvPolynomial.C (σ := T) ∘ y := by
    apply D.independent A ⊥
    change P *ᵥ _ = P *ᵥ _
    rw [← he]
    funext i
    rw [← RingHom.map_mulVec,← RingHom.map_mulVec]
    exact congrArg MvPolynomial.C (congrFun hxy i)
  exact funext fun i => C_injective T K (congrFun h i)

theorem inject_scalar (hc : Function.Injective D.c) {u : T → K} {π : Part s}
    (hu : RegularAt D u π) : Function.Injective (scalar D A u π).mulVec := by
  have hn : eval u (entry D A K π).det ≠ 0 := by
    rw [det_of_isLowerTriangular _ (axes D A hc K π).global_lower,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [entry_diag D A hc,product,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    rw [map_pow,delta,map_sub,eval_X,eval_X]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hu _ e.property))
  have h : Function.Injective ((entry D A K π).map (eval u)).mulVec := by
    apply Matrix.mulVec_injective_of_det_ne_zero
    exact fun he => hn (((eval u).map_det (entry D A K π)).trans he)
  intro x y hxy
  rw [scalar,frame,Matrix.map_mul,← mulVec_mulVec,← mulVec_mulVec] at hxy
  exact h (inject_bottom D A hc u hxy)

end Bridge

end Collisions

end
end CommutingLifts
