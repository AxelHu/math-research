import MovingExceptions.MovingRows

/-! Choosing a single linear section of the row map makes the variation
linear in the velocity as well. Its restriction to the moving span is
intrinsic by the differentiated relations. -/
namespace MovingExceptions

open Module Submodule

variable {ι W K E : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]

omit [FiniteDimensional K E] [FiniteDimensional ℝ W] in
theorem row_section (D : W →ₗ[ℝ] E) (a : ι → W) :
    ∃ r : E →ₗ[K] (ι → K), ∀ x ∈ rowSpace K D a, combine D (r x) a = x := by
  let A := Fintype.linearCombination K (fun i => D (a i))
  have he : A.range = rowSpace K D a := Fintype.range_linearCombination K _
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨r,hr⟩ := s.exists_extend
  refine ⟨r,fun x hx => ?_⟩
  rw [← he] at hx
  let y : A.range := ⟨x,hx⟩
  have eq : r x = s y := LinearMap.congr_fun hr y
  rw [eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hs y)

noncomputable def velocityMap (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W))
    (r : E →ₗ[K] (ι → K)) : J →ₗ[ℝ] (E →ₗ[K] (E ⧸ rowSpace K D a)) where
  toFun b := ((rowSpace K D a).mkQ.comp
    (Fintype.linearCombination K (fun i => D (b.val i)))).comp r
  map_add' b c := by
    ext x
    change (rowSpace K D a).mkQ (combine D (r x) (b.val + c.val)) =
      (rowSpace K D a).mkQ (combine D (r x) b.val) + (rowSpace K D a).mkQ (combine D (r x) c.val)
    rw [map_add,map_add]
  map_smul' t b := by
    ext x
    simp only [LinearMap.comp_apply,Fintype.linearCombination_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,map_smul,RingHom.id_apply,LinearMap.smul_apply]
    rw [← LinearMap.map_smul_of_tower,Finset.smul_sum]
    apply congrArg (rowSpace K D a).mkQ
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

omit [FiniteDimensional K E] [FiniteDimensional ℝ W] in
theorem velocity_apply (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W))
    (r : E →ₗ[K] (ι → K)) (b : J) (x : E) :
    velocityMap D a J r b x = (rowSpace K D a).mkQ (combine D (r x) b.val) := rfl

theorem velocity_on_rows (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W))
    (r : E →ₗ[K] (ι → K)) (hr : ∀ x ∈ rowSpace K D a, combine D (r x) a = x)
    (b : J) (hb : AdmissibleVelocity K D a b.val) (c : ι → K) :
    velocityMap D a J r b (combine D c a) = (rowSpace K D a).mkQ (combine D c b.val) := by
  have hsub (d : ι → K) (z : ι → W) :
      combine D (d - c) z = combine D d z - combine D c z := by
    simp [combine,sub_smul,Finset.sum_sub_distrib]
  rw [velocity_apply]
  apply (Submodule.Quotient.eq _).mpr
  rw [← hsub]
  apply hb.relations
  rw [hsub,hr _ (combine_mem D c a),sub_self]

theorem velocity_single (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W))
    (r : E →ₗ[K] (ι → K)) (hr : ∀ x ∈ rowSpace K D a, combine D (r x) a = x)
    (b : J) (hb : AdmissibleVelocity K D a b.val) (i : ι) :
    velocityMap D a J r b (D (a i)) = (rowSpace K D a).mkQ (D (b.val i)) := by
  classical
  have h (z : ι → W) : combine D (Pi.single i (1 : K)) z = D (z i) := by
    change Fintype.linearCombination K (fun j => D (z j)) (Pi.single i (1 : K)) = _
    rw [Fintype.linearCombination_apply_single,one_smul]
  simpa only [h] using velocity_on_rows D a J r hr b hb (Pi.single i 1)

end MovingExceptions
