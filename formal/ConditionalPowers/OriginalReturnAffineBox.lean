import ConditionalPowers.OriginalReturnAffineCover
import ConditionalPowers.OriginalReturnLocalBox

/-! The local upper box estimate for an affine observation needs only
exact dimensionality of the projected restricted laws. The rank used
in the variational expression is still the actual derivative rank. -/

noncomputable section
open Set Real Metric
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {S : Sources F}

theorem Test.affine_rank (P : S.Test) {O : Set F} (L : F →L[ℝ] Y) (v : Y)
    (ne : O.Nonempty) :
    Module.finrank ℝ (P.plane.map L.toLinearMap) ≤ P.rank O (fun w => L w + v) := by
  obtain ⟨x,hx⟩ := ne
  unfold Test.rank
  apply le_csSup
  · refine ⟨Module.finrank ℝ Y,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact Submodule.finrank_le _
  · refine ⟨x,hx,?_⟩
    dsimp
    rw [(L.hasFDerivAt.add_const v).fderiv]

theorem affine_cover (S : Sources F) (O : Set F) (L : F →L[ℝ] Y) (v : Y) :
    S.PlaneCover O (fun w => L w + v) := by
  let G := fun w => L w + v
  intro K compact inside
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn
    (f := G) (L.continuous.add continuous_const).continuousOn
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  have bound (w) (hw : w ∈ K) : ‖G w‖ ≤ R := (hB w hw).trans (le_max_left _ _)
  refine ⟨Module.finrank ℝ Y * log (1+4*R),?_⟩
  intro P y t ht
  by_cases hit : ∃ x ∈ K, x-y ∈ P.plane
  · obtain ⟨x,hx,px⟩ := hit
    obtain ⟨n,z,hn,cover⟩ := translate_cover (P.plane.map L.toLinearMap) (G x) hR
      (zero_lt_one.trans ht).le (P.affine_rank L v ⟨x,inside hx⟩)
    refine ⟨n,z,hn,?_⟩
    intro w hw pw
    apply cover (G w)
    · refine ⟨w-x,?_,?_⟩
      · rw [←sub_sub_sub_cancel_right w x y]
        exact P.plane.sub_mem pw px
      · change L (w-x) = L w + v - (L x + v)
        rw [map_sub,add_sub_add_right_eq_sub]
    · exact (norm_sub_le _ _).trans (by linarith [bound x hx,bound w hw])
  · refine ⟨0,Fin.elim0,by simpa using (exp_pos (t*P.rank O G +
        Module.finrank ℝ Y * log (1+4*R))).le,?_⟩
    exact fun w hw pw => (hit ⟨w,hw,pw⟩).elim

theorem Axes.affine_box [ProperSpace F] (A : S.Axes) (exactness : A.Exact)
    {K O : Set F} (ou : IsOpen O) (compact : IsCompact K) (inside : K ⊆ O)
    (L : F →L[ℝ] Y) (v : Y) :
    let G := fun w => L w + v
    BoxProducts.coversAtMost (G '' (S.X ∩ K)) ⟨A.value O G,A.value_nonneg O G exactness⟩ :=
  A.local_box exactness ou compact inside
    (fun x _ => (L.analyticAt x).add analyticAt_const) (S.affine_cover O L v)

end ConditionalPowers.OriginalReturnProducts.Sources
