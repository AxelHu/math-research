import PlanarPins.Equality

/-! Sharpness for the exact numerical constraints, without claiming geometric realizability. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


variable {t a b : ℝ} {f g X : ℝ → ℝ} (S : Shape t f g X)

theorem clock {t : ℝ} (h : 1/2 < t) (h' : t ≤ 2) :
    0 ≤ rho t ∧ rho t ≤ 1 ∧ 1-stop t = rho t ∧
      bend t ≤ stop t ∧ stop t+bend t = t := by
  unfold bend stop rho
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · ring
  exact ⟨by linarith,by ring⟩

namespace Shape

include S

theorem space (h : 1/2 < t) (h' : t ≤ 2) : Profile 2 0 X := by
  have hr := (clock h h').1
  constructor
  · rw [S.spatialEq 0 ⟨le_rfl,zero_le_one⟩,spatial,min_eq_left hr]
  · intro y hy
    rw [zero_mul,S.spatialEq y hy]
    exact le_min hy.1 hr
  · intro x hx y hy hxy
    rw [S.spatialEq x hx,S.spatialEq y hy,spatial,spatial]
    exact min_le_min hxy le_rfl
  · intro x y hx hxy hy
    rw [S.spatialEq x ⟨hx,hxy.trans hy⟩,S.spatialEq y ⟨hx.trans hxy,hy⟩,spatial,spatial]
    rcases le_total x (rho t) with hk|hk
    · rw [min_eq_left hk]
      linarith only [hxy,min_le_left y (rho t)]
    · rw [min_eq_right hk]
      linarith only [hxy,min_le_right y (rho t)]

theorem distance (h : 1/2 < t) (h' : t ≤ 2) : Distance g X := by
  intro y hy
  have hw := S.sourceBound y hy
  rw [source_decomposition,←S.spatialEq y hy] at hw
  rw [S.finalSource,S.spatialEq 1 ⟨zero_le_one,le_rfl⟩,spatial,min_eq_right (clock h h').2.1]
  unfold source rho
  linarith only [hw]

theorem charges (h : 1/2 < t) (h' : t ≤ 2) (F : Profile 2 t f) :
    Steps t f X := by
  obtain ⟨_,_,hr,hw,ht⟩ := clock h h'
  refine ⟨h,h',F,S.space h h',?_⟩
  intro a b ha hab hb hp
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha,hab.le.trans hb⟩
  have hb' : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab.le,hb⟩
  rw [S.spatialEq _ (reflect ha'), S.spatialEq _ (reflect hb'), spatial, spatial]
  rcases le_total b (stop t) with hy|hy
  · rw [min_eq_right (by linarith only [hy,hab,hr]),min_eq_right (by linarith only [hy,hr])]
    linarith only [L_quota F 1 ha hab.le hb]
  have hs : bend t ≤ a := by unfold bend; linarith only [hy,hp]
  have h₁ := (F.mono hb' ⟨zero_le_one,le_rfl⟩ hb).trans S.finalPin.le
  have h₂ := S.pin a ha'
  have h₃ := L_value F 1 ha hab.le hb
  unfold pinFloor at h₂
  rw [min_eq_left (by linarith only [hy,hr] : 1-b ≤ rho t)]
  rcases le_total a (stop t) with hx|hx
  · have hu : a+bend t ≤ f a :=
      (le_min (by linarith only [hs] : a+bend t ≤ 2*a)
        (le_min le_rfl (by linarith only [ht,hx]))).trans h₂
    rw [min_eq_right (by linarith only [hx,hr])]
    linarith only [hr,ht,h₁,hu,h₃]
  · have hu : t ≤ f a :=
      (le_min (by linarith only [ht,hx,hs] : t ≤ 2*a)
        (le_min (by linarith only [ht,hx]) le_rfl)).trans h₂
    rw [min_eq_left (by linarith only [hx,hr])]
    linarith only [h₁,hu,h₃]

end Shape

theorem rigidity_iff (h : 1/2 < t) (h' : t ≤ 2) (F : Profile 2 t f) (hz : g 0 = 0) :
    (Steps t f X ∧ source t ≤ g 1 ∧ Distance g X) ↔ Shape t f g X :=
  ⟨fun ⟨H,h₁,h₂⟩ => equality H hz h₁ h₂,
    fun R => ⟨R.charges h h' F,R.finalSource.ge,R.distance h h'⟩⟩

end PlanarPins
