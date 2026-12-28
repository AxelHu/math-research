import WeakEmbeddings

/-!
# Recovering strong separation from the segment criterion

The strong-separation corollary below does not invoke the old strong-separation
embedding theorem. It uses its elementary separation estimates at a cut.
-/
noncomputable section
namespace SegmentCriterion

open AffineEmbeddings WeakEmbeddings

variable {E F I J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype I] [Fintype J]
  {φ : I → Sim E} {ψ : J → Sim F} {X : Set E} {Y : Set F}

/-- A single point of the attractor separates all different words on a cut. -/
theorem clusters_of_strong (hY : Attr ψ Y) (h : Separate ψ Y) :
    Clusters ψ Y := by
  classical
  obtain ⟨z,hz⟩ := hY.ne
  obtain ⟨g,hg,gap⟩ := h.gap hY
  have probe : CutProbes ψ {z} g := by
    intro s _ _ u v hu hv ne
    refine ⟨z, Finset.mem_singleton_self z, ?_⟩
    have far := hu.gap hv (fun e => ne (congrArg _ e)) hY gap hg hz hz
    apply le_of_mul_le_mul_left _ (word ψ u).pos
    rw [← Sim.dist_act, Sim.act_back, mul_comm]
    exact (mul_le_mul_of_nonneg_left hu.upper hg.le).trans far.le
  exact probe.clusters hg hY

omit [FiniteDimensional ℝ F] in
/-- A segment would provide arbitrarily long equally spaced chains. -/
theorem no_segment_of_strong (hY : Attr ψ Y) (h : Separate ψ Y) :
    NoSegment Y := by
  obtain ⟨g,hg,gap⟩ := h.gap hY
  obtain ⟨_,u,_,hu,ratios⟩ := hY.ratios
  obtain ⟨D,hD,diam⟩ := hY.bds
  have chain := gap.chains hg hY (fun i => (ratios i).2) hu (zero_le_one.trans hD) diam
  obtain ⟨m,hm⟩ := exists_nat_gt (2*(D/g)+1)
  have avoids := chain.avoids hm.le
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
  intro x v hv
  by_contra! seg
  have hx : x ∈ Y := by simpa using seg 0 le_rfl zero_le_one
  let w := (m:ℝ)⁻¹ • v
  have hw : w ≠ 0 := smul_ne_zero (inv_pos.mpr hm0).ne' hv
  obtain ⟨j,hj,missing⟩ := avoids x hx w hw
  have inside : x + j • w ∈ Y := by
    unfold w
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← div_eq_mul_inv]
    exact seg _ (by positivity) ((div_le_one hm0).mpr (by exact_mod_cast hj))
  have impossible := missing _ inside
  rw [dist_self] at impossible
  exact impossible.not_ge (by positivity)

/-- The older conclusion, now deduced from the general no-segment theorem. -/
theorem strong_from_weak (hX : Attr φ X) (hY : Attr ψ Y) (h : Separate ψ Y)
    {f : Emb E F} (maps : Set.MapsTo (ev f) X Y)
    (nonconstant : ∃ x ∈ X, ∃ y ∈ X, ev f x ≠ ev f y) (i : I) :
    (∃ n : ℕ, 0 < n ∧ ∃ v : List J, v ≠ [] ∧ (φ i).r ^ n = (word ψ v).r) ∧
    (∃ c : J → ℚ, (∀ j, 0 ≤ c j) ∧
      ∑ j, (c j:ℝ) * Real.log (ψ j).r = Real.log (φ i).r) := by
  obtain ⟨x,hx,y,hy,ne⟩ := nonconstant
  have clusters := clusters_of_strong hY h
  have noSegment := no_segment_of_strong hY h
  exact ⟨WeakEmbeddings.affine_image hX hY clusters noSegment maps hx hy ne i,
         WeakEmbeddings.log_cone hX hY clusters noSegment maps hx hy ne i⟩

end SegmentCriterion

#print axioms SegmentCriterion.clusters_of_strong
#print axioms SegmentCriterion.no_segment_of_strong
#print axioms SegmentCriterion.strong_from_weak
