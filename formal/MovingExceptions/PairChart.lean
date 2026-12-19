import MovingExceptions.DirectionChart

/-! A free row g and a second row of the form λg+f with f in a
fixed proper subspace. The open chart has the predicted Hausdorff
dimension in the actual coefficient space. -/
noncomputable section
namespace MovingExceptions.Fixed
open Module Set MeasureTheory
open scoped ENNReal

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

abbrev Chart (U : Submodule ℝ W) := W × ℝ × U

def pair (U : Submodule ℝ W) (p : Chart U) : Fin 2 → W :=
  ![p.1,p.2.1 • p.1 + p.2.2.val]

def undo (U : Submodule ℝ W) (R : W →L[ℝ] U) (l : W →L[ℝ] ℝ)
    (a : Fin 2 → W) : Chart U :=
  (a 0,l (a 1) / l (a 0),R (a 1 - (l (a 1) / l (a 0)) • a 0))

omit [FiniteDimensional ℝ W] in
theorem undo_pair (U : Submodule ℝ W) (R : W →L[ℝ] U) (l : W →L[ℝ] ℝ)
    (hr : ∀ u : U, R u.val = u) (hl : ∀ u : U, l u.val = 0)
    (p : Chart U) (hp : 0 < l p.1) : undo U R l (pair U p) = p := by
  have eq : l (pair U p 1) / l (pair U p 0) = p.2.1 := by
    change l (p.2.1 • p.1 + p.2.2.val) / l p.1 = p.2.1
    rw [map_add,map_smul,hl,add_zero,smul_eq_mul,mul_div_cancel_right₀ _ hp.ne']
  unfold undo
  rw [eq]
  change (p.1,p.2.1,R (p.2.1 • p.1 + p.2.2.val - p.2.1 • p.1)) = p
  rw [add_sub_cancel_left,hr]

omit [FiniteDimensional ℝ W] in
theorem pair_smooth (U : Submodule ℝ W) : ContDiff ℝ 1 (pair U) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_fst
  change ContDiff ℝ 1 (fun p : Chart U => p.2.1 • p.1 + U.subtypeL p.2.2)
  fun_prop

omit [FiniteDimensional ℝ W] in
theorem undo_smooth (U : Submodule ℝ W) (R : W →L[ℝ] U) (l : W →L[ℝ] ℝ) :
    ContDiffOn ℝ 1 (undo U R l) {a | 0 < l (a 0)} := by
  have hd : ContDiffOn ℝ 1 (fun a : Fin 2 → W => l (a 1) / l (a 0))
      {a | 0 < l (a 0)} :=
    ContDiffOn.div (by fun_prop) (by fun_prop) (fun _ hp => ne_of_gt hp)
  exact ContDiffOn.prodMk (by fun_prop) (ContDiffOn.prodMk hd
    (R.contDiff.comp_contDiffOn ((show ContDiffOn ℝ 1 (fun a : Fin 2 → W => a 1)
      {a | 0 < l (a 0)} by fun_prop).sub (hd.smul (by fun_prop)))))

theorem pair_dimension (U : Submodule ℝ W) (hu : U ≠ ⊤) :
    dimH (Set.range (pair U)) = finrank ℝ W + 1 + finrank ℝ U := by
  obtain ⟨x,hx⟩ := Set.not_univ_subset.mp (show ¬ (Set.univ : Set W) ⊆ U from
    fun h => hu (top_unique h))
  obtain ⟨f,hf,hUf⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let l := f.toContinuousLinearMap
  let R := g.toContinuousLinearMap
  let D : Set (Chart U) := {p | 0 < l p.1}
  let P : Set (Fin 2 → W) := {a | 0 < l (a 0)}
  have hop : IsOpen D := isOpen_lt continuous_const (by fun_prop)
  have hx' : ((f x)⁻¹ • x,0,0) ∈ D := by
    change 0 < f ((f x)⁻¹ • x)
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hf]
    exact one_pos
  have hc : Convex ℝ P := convex_halfSpace_gt
    (f := fun a : Fin 2 → W => l (a 0)) ⟨fun _ _ => map_add _ _ _,fun _ _ => map_smul _ _ _⟩ 0
  have hi : pair U '' D ⊆ P := by rintro _ ⟨p,hp,rfl⟩; exact hp
  have eq : undo U R l '' (pair U '' D) = D := by
    rw [image_image]
    exact Eq.trans (image_congr (fun p hp => undo_pair U R l
      (fun u => LinearMap.congr_fun hg u) (fun u => hUf u.property) p hp)) (image_id D)
  have hlow := (undo_smooth U R l).dimH_image_le hc hi
  rw [eq,Real.dimH_of_mem_nhds (hop.mem_nhds hx')] at hlow
  have hupp := (pair_smooth U).dimH_range_le
  have he : (finrank ℝ (Chart U) : ENNReal) = finrank ℝ W + 1 + finrank ℝ U := by
    simp [Chart,finrank_prod,add_assoc]
  rw [← he]
  exact le_antisymm hupp (hlow.trans (dimH_mono (image_subset_range _ _)))

end MovingExceptions.Fixed
