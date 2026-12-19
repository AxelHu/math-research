import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MultiplicativeConvolutions.SetProductReduction
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The infinite sides of the support box come from the actual stationary
similarities: a nontrivial finite support cannot be invariant under an
injective map that strictly contracts its diameter. -/
noncomputable section
namespace MultiplicativeConvolutions.StationaryLawInfiniteSupport
open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.SetProductReduction
open scoped ENNReal NNReal Topology

theorem support_stays_of_stationarity {μ : Measure ℝ} {m : ℕ}
    (w : Fin m→ℝ≥0∞) (b c : Fin m→ℝ)
    (h : μ=∑ j,w j • μ.map (fun y=>b j+c j*y))
    (j : Fin m) (hw : 0<w j) :
    MapsTo (fun x=>b j+c j*x) μ.support μ.support := by
  intro x hx
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp hU
  apply lt_of_lt_of_le ?_ (measure_mono hSub)
  let V := Metric.ball (b j+c j*x) ε
  have hF : Continuous (fun y : ℝ=>b j+c j*y) := by fun_prop
  have hPre : (fun y=>b j+c j*y) ⁻¹' V∈𝓝 x := hF.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  have hP := (Measure.mem_support_iff_forall _).mp hx _ hPre
  have hM : μ V=(∑ i : Fin m,w i • μ.map (fun y=>b i+c i*y)) V := congrArg (fun ν : Measure ℝ=>ν V) h
  rw [hM,Measure.finset_sum_apply _ _]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=fun i : Fin m=>
    (w i • μ.map (fun y=>b i+c i*y)) V) (fun i _=>zero_le _) (Finset.mem_univ j))
  change 0<(w j • μ.map (fun y=>b j+c j*y)) V
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hF.measurable isOpen_ball.measurableSet]
  exact ENNReal.mul_pos hw.ne' hP.ne'

theorem infinite_support_of_nontrivial_stationary {μ : Measure ℝ} (h : AffineStationary μ)
    (hμ : μ.support.Nontrivial) :
    μ.support.Infinite := by
  classical
  obtain ⟨m,w,b,c,hB,hW,hS⟩ := h
  have hm : m≠0 := by intro e; subst m; simp at hW
  let j : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
  let f (x : ℝ) := b j+c j*x
  let U := μ.support
  have hb : 0 < |c j| := (hB j).2.1
  have hL : |c j|<1 := (hB j).2.2
  have hMaps : MapsTo f U U := support_stays_of_stationarity w b c hS j (hB j).1
  have hDist (x y : ℝ) : dist (f x) (f y)=|c j| * dist x y := by
    rw [Real.dist_eq,Real.dist_eq,←abs_mul]
    congr 1
    dsimp [f]
    ring
  have hInj : Function.Injective f := by
    intro x y he
    have hh := hDist x y
    rw [he,dist_self] at hh
    exact dist_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hb.ne')
  by_contra! hFinite
  have hfS : f '' U=U := Set.eq_of_subset_of_ncard_le hMaps.image_subset
    (Set.ncard_image_of_injective U hInj).ge hFinite
  have hLip : LipschitzWith ⟨|c j|,hb.le⟩ f :=
    LipschitzWith.of_dist_le_mul fun x y=>le_of_eq (hDist x y)
  have hD := hLip.diam_image_le U hFinite.isBounded
  have hp := Metric.diam_pos hμ hFinite.isBounded
  rw [hfS] at hD
  change Metric.diam U≤|c j| * Metric.diam U at hD
  exact (not_lt_of_ge hD) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hL hp)


end MultiplicativeConvolutions.StationaryLawInfiniteSupport
