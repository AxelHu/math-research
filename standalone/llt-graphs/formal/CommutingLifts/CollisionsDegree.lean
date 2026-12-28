module
public import CommutingLifts.CollisionsCentered

/-!
# Degrees of the normalized all-row frame and its coordinates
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


omit [Fintype L] in
theorem bot_degree (hc : Function.Injective D.c) (i : g.Tableau A) :
    D.w A ⊥ i = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  exact ite_eq_right (fun a => e.property.ne (hc a))

omit [Fintype L] in
theorem pair_degree (hc : Function.Injective D.c) (e : Edge T) (i : g.Tableau A) :
    D.w A (onePair D.c e) i = power D A i e := by
  unfold Grid.Setting.w Grid.exponent
  rw [Fintype.sum_eq_single e]
  · exact ite_eq_left (show onePair D.c e (D.c e.val.1) (D.c e.val.2) from
      (unique_pair hc _ _).mpr rfl)
  · intro f h
    exact ite_eq_right (fun a => h ((unique_pair hc e f).mp a))

theorem bot_homogeneous (hc : Function.Injective D.c) (w : A.Word) (i : g.Tableau A) :
    (D.whole A K ⊥ w i).IsHomogeneous 0 := by
  let W := (g.tableData A D.c D.b D.ok).edges K
  have h : W.mass ⊥ W.shift = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact ite_eq_right (fun a => e.property.ne (hc a))
  have hd : (D.whole A K ⊥ w i).IsHomogeneous (W.mass ⊥ W.shift + D.w A ⊥ i) :=
    g.full_degree A D.c D.b D.ok ⊥ i w
  rwa [h,zero_add,bot_degree D A hc] at hd

theorem entry_degree (hc : Function.Injective D.c) (π : Part s) (i j : g.Tableau A) :
    (entry D A K π i j).IsHomogeneous (D.w A π j) := by
  have h : Degree.slice (D.w A ⊥ i) (D.w A π j) (entry D A K π i j) = entry D A K π i j :=
    (D.R A K).step_degree (g.symbols A D.c D.b D.ok) (g.table_degree A D.c D.b D.ok) π ⊥ bot_le i j
  rw [bot_degree D A hc,Degree.at_zero] at h
  rw [← h]
  exact homogeneousComponent_isHomogeneous _ _

theorem frame_degree (hc : Function.Injective D.c) (π : Part s) (w : A.Word) (j : g.Tableau A) :
    (frame D A K π w j).IsHomogeneous (D.w A π j) := by
  rw [frame,Matrix.mul_apply]
  apply IsHomogeneous.sum
  intro i _
  simpa only [zero_add] using
    (bot_homogeneous D A hc (K := K) w i).mul (entry_degree D A hc π i j)

end Bridge

end Collisions

end
end CommutingLifts
