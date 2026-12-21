import PlanarPins.Channels

/-! The nearly parallel region and the dyadic transverse ranges are charged separately. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


variable {X I J F : Type*} [Fintype I] [Fintype J] [MeasurableSpace F]
  {ν : Measure F} {a A B H : ℝ}

/-- The change of variables is an analytic input, for each nonparallel
range separately. The number of second arcs is controlled by their
total width. The near set has no angular table estimate. -/
structure Split (T : AngularField X I ν H) (C : Channels X I J a A B)
    (x y : X) (d n : ℝ) where
  near : Set F
  measure : MeasurableSet near
  small : ν.real near ≤ a*d
  levels : ℕ
  count : (levels:ℝ) ≤ n
  angle : Fin levels → ℝ
  pos : ∀ l, 0 < angle l
  arcs : Fin levels → Finset J
  width : ∀ l, (arcs l).card*a ≤ angle l*d
  far : F → Fin levels → ℝ
  integrable : ∀ l, Integrable (fun p => far p l) ν
  cover : ∀ p ∉ near, T.cross x y p ≤ ∑ l, far p l
  outside : ∀ p ∈ near, 0 ≤ ∑ l, far p l
  transverse : ∀ l, (∫ p, far p l ∂ν) ≤ C.shell x y (angle l) (arcs l)

namespace AngularField

variable (T : AngularField X I ν H)

theorem diagonal [IsProbabilityMeasure ν] (x : X) :
    (∫ p, T.cross x x p ∂ν) ≤ H^2 := by
  simpa using integral_mono (T.cross_integrable x x) (integrable_const (H^2))
    (T.cross_bound x x)

theorem pair [IsFiniteMeasure ν] (C : Channels X I J a A B)
    {x y : X} {d n : ℝ} (hd : 0 ≤ d) (S : Split T C x y d n) :
    (∫ p, T.cross x y p ∂ν) ≤ (a*H^2+n*(A*B))*d := by
  have hi : Integrable (S.near.indicator fun _ => H^2) ν :=
    (integrable_const _).indicator S.measure
  have hj : Integrable (fun p => ∑ l, S.far p l) ν :=
    integrable_finset_sum _ fun l _ => S.integrable l
  have hp : T.cross x y ≤ fun p => S.near.indicator (fun _ => H^2) p + ∑ l, S.far p l := by
    intro p
    dsimp only
    by_cases h : p ∈ S.near
    · rw [Set.indicator_of_mem h]
      exact (T.cross_bound x y p).trans (le_add_of_nonneg_right (S.outside p h))
    · rw [Set.indicator_of_notMem h,zero_add]
      exact S.cover p h
  have ht := integral_mono (T.cross_integrable x y) (hi.add hj) hp
  simp only [Pi.add_apply] at ht
  rw [integral_add hi hj,integral_indicator S.measure,setIntegral_const,
    smul_eq_mul,integral_finset_sum _ (fun l _ => S.integrable l)] at ht
  have hs := sum_le_sum (s:=univ) (fun l _ => (S.transverse l).trans
    (C.shell_bound x y (S.pos l) (S.arcs l) (S.width l)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hu := mul_le_mul_of_nonneg_right S.count (mul_nonneg (mul_nonneg C.posA C.posB) hd)
  linarith only [ht,hs,hu,mul_le_mul_of_nonneg_right S.small (sq_nonneg H)]

end AngularField

end PlanarPins
