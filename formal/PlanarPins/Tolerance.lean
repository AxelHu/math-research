import PlanarPins.Control
import PlanarPins.Equality

/-! A single tolerance controls both endpoints and every intermediate depth. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


/-- All estimates hold simultaneously, so the depth can depend on the data. -/
structure CloseShape (t η : ℝ) (f g X : ℝ → ℝ) : Prop where
  finalPin : |f 1-t| ≤ η
  finalSource : |g 1-source t| ≤ η
  pin : ∀ y ∈ Icc (0:ℝ) 1, pinFloor t y-η ≤ f y
  space : ∀ y ∈ Icc (0:ℝ) 1, |X y-spatial t y| ≤ η
  sourceBound : ∀ y ∈ Icc (0:ℝ) 1, sourceFloor t y-η ≤ g y

variable {t e U : ℝ} {f g X : ℝ → ℝ}

theorem close_shape (S : Steps (t-e) f X)
    (hz : g 0 = 0) (hs : source t-e ≤ g 1) (D : Distance g X)
    (hn : 0 ≤ e) (he : 2*e ≤ bend t) (hU : 2*e ≤ bend t*U) :
    CloseShape t (9*e+2*U) f g X := by
  have hp : 0 < bend t := by
    unfold bend stop
    linarith only [hn,S.floor]
  have h₀ := D 0 ⟨le_rfl,zero_le_one⟩
  rw [hz,S.space.zero] at h₀
  have hh : source t = 1+rho t := by unfold source rho; ring
  have hx : rho t-e ≤ X 1 := by linarith only [hs,h₀,hh]
  obtain ⟨u,v,a,W⟩ := S.witness
  have H := S.bounds hn he hx W
  have hu := W.crossing.point.1
  have hlu := le_of_mul_le_mul_left (H.early.trans hU) hp
  have hxu : X 1 ≤ rho t+3*e+u := H.top
  have hfinal := S.pin.floor 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_,?_,?_⟩
  · linarith only [hfinal,hn,hu,hlu]
  · linarith only [H.final,hn,hu,hlu]
  · linarith only [hs,hn,hu,hlu]
  · linarith only [hh,h₀,hxu,hn,hu,hlu]
  · intro y hy
    linarith only [H.pin S hn hx hy,hlu]
  · intro y hy
    exact (H.space S hn hx hy).trans (by linarith only [hn,hu,hlu])
  · intro y hy
    have hh' := (abs_le.mp (H.space S hn hx hy)).1
    rw [source_decomposition]
    linarith only [D y hy,hxu,hh',hh,hs,hlu,hn]

theorem CloseShape.relax {e' : ℝ} (H : CloseShape t e f g X) (h : e ≤ e') :
    CloseShape t e' f g X := by
  refine ⟨H.finalPin.trans h,H.finalSource.trans h,?_,fun _ hy => (H.space _ hy).trans h,?_⟩
  · intro y hy
    linarith only [H.pin y hy,h]
  · intro y hy
    linarith only [H.sourceBound y hy,h]

end PlanarPins
