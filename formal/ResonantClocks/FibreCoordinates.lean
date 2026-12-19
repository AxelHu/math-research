import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic

/-! Local constancy with respect to the first coordinate on a common
box. The rank comparison uses only a one-sided rank bound. -/
noncomputable section
namespace ResonantClocks.Factor
open Set Filter Topology Metric Module
variable {P Q E Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ Z] in
theorem first_coordinate {p : P} {q : Q} (f : P × Q → Z)
    (hf : ∀ᶠ x in 𝓝 (p,q), DifferentiableAt ℝ f x ∧
      ∀ u : P, fderiv ℝ f x (u,0) = 0) :
    ∀ᶠ x in 𝓝 (p,q), f x = f (p,x.2) := by
  obtain ⟨U,hu,V,hv,hh⟩ := mem_nhds_prod_iff.mp hf
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hu
  have hm : ball p r ×ˢ V ∈ 𝓝 (p,q) :=
    mem_nhds_prod_iff.mpr ⟨_,ball_mem_nhds _ hr,_,hv,Subset.rfl⟩
  filter_upwards [hm] with x hx
  let g := fun t : P => f (t,x.2)
  have hd (t : P) (ht : t ∈ ball p r) : HasFDerivAt g (0 : P →L[ℝ] Z) t := by
    have h := hh (show (t,x.2) ∈ U ×ˢ V from ⟨hb ht,hx.2⟩)
    have he : HasFDerivAt (fun w => (w,x.2)) (ContinuousLinearMap.inl ℝ P Q) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ t)
    have hh' : HasFDerivAt g ((fderiv ℝ f (t,x.2)).comp (ContinuousLinearMap.inl ℝ P Q)) t :=
      h.1.hasFDerivAt.comp t he
    rwa [show (fderiv ℝ f (t,x.2)).comp (ContinuousLinearMap.inl ℝ P Q) = 0 from
      ContinuousLinearMap.ext h.2] at hh'
  have hp : p ∈ ball p r := mem_ball_self hr
  have hc : EqOn g (fun _ => g p) (ball p r) :=
    isOpen_ball.eqOn_of_fderiv_eq (convex_ball p r).isPreconnected
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (g p))
      (fun t ht => (hd t ht).fderiv.trans (hasFDerivAt_const (𝕜 := ℝ) (g p) t).fderiv.symm) hp rfl
  exact hc hx.1

omit [FiniteDimensional ℝ E] in
theorem detect (D : E →L[ℝ] Y) (L : Y →L[ℝ] Q)
    (hs : Function.Surjective (L.comp D)) (hr : finrank ℝ D.range ≤ finrank ℝ Q)
    {x : E} (hx : L (D x) = 0) : D x = 0 := by
  let R := L.toLinearMap.comp D.range.subtype
  have hR : Function.Surjective R := by
    intro z
    obtain ⟨u,hu⟩ := hs z
    exact ⟨⟨D u,⟨u,rfl⟩⟩,hu⟩
  have hdim := R.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hR,finrank_top] at hdim
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm hr hdim)).mpr hR
  exact congrArg Subtype.val (hi (show R ⟨D x,⟨x,rfl⟩⟩ = R 0 from hx.trans (map_zero R).symm))

end ResonantClocks.Factor
