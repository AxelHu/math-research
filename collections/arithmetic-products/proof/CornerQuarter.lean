import CornerPositive

/-! At the upper endpoint four disjoint pieces would fit their four
shrunken collars inside a strictly smaller collar without loss of length. -/
noncomputable section
namespace CornerProjection.Ratio
open Set Filter Metric MeasureTheory Topology
open scoped ENNReal

variable (p : Ratio)

theorem collar_volume (t : ℝ) (i : Fin 4) (A : Set ℝ) :
    volume (p.piece t i '' A) = ENNReal.ofReal p.d * volume A := by
  let f (x : ℝ) := p.d⁻¹ * (-p.offset t i + x)
  have h₁ : Function.LeftInverse f (p.piece t i) := by
    intro x
    simp [f,piece,p.pos.ne']
  have h₂ : Function.RightInverse f (p.piece t i) := by
    intro x
    simp [f,piece,p.pos.ne']
  rw [Set.image_eq_preimage_of_inverse h₁ h₂]
  change volume ((fun x => -p.offset t i + x) ⁻¹' ((fun x => p.d⁻¹ * x) ⁻¹' A)) = _
  rw [measure_preimage_add,Real.volume_preimage_mul_left (inv_ne_zero p.pos.ne'),
    inv_inv,abs_of_pos p.pos]

theorem collar_open (t : ℝ) (i : Fin 4) {A : Set ℝ} (hA : IsOpen A) :
    IsOpen (p.piece t i '' A) := by
  let f (x : ℝ) := p.d⁻¹ * (-p.offset t i + x)
  have h₁ : Function.LeftInverse f (p.piece t i) := by
    intro x
    simp [f,piece,p.pos.ne']
  have h₂ : Function.RightInverse f (p.piece t i) := by
    intro x
    simp [f,piece,p.pos.ne']
  rw [Set.image_eq_preimage_of_inverse h₁ h₂]
  exact hA.preimage (show Continuous f by unfold f; fun_prop)

theorem every_slope_at_quarter (hd : p.d = 1 / 4) (t : ℝ) : t ∈ p.collisions := by
  by_contra h
  obtain ⟨g,hg,sep⟩ := p.gap h
  let E := p.image t
  let A := thickening g E
  let B (i : Fin 4) := p.piece t i '' A
  have near (i : Fin 4) {x : ℝ} (hx : x ∈ B i) :
      ∃ z ∈ E, dist x (p.piece t i z) < g / 4 := by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨z,hz,huz⟩ := mem_thickening_iff.mp hu
    refine ⟨z,hz,?_⟩
    rw [show dist (p.piece t i u) (p.piece t i z) = p.d * dist u z from
      ((p.projectedCode t).S i).dist_mul u z, hd]
    linarith
  have disj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨z,hz,hxz⟩ := near i hi
    obtain ⟨w,hw,hxw⟩ := near j hj
    have hb := (sep i j hij z hz w hw).trans
      (dist_triangle (p.piece t i z) x (p.piece t j w))
    rw [dist_comm _ x] at hb
    linarith
  have eq : volume (⋃ i, B i) = volume A := by
    rw [measure_iUnion disj (fun i => (p.collar_open t i isOpen_thickening).measurableSet),
      tsum_fintype]
    unfold B
    simp_rw [p.collar_volume]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),hd]
    norm_num
  obtain ⟨a,ha,minimal⟩ := (p.compact_image t).exists_isMinOn ⟨0,p.image_zero t⟩
    (continuous_id.continuousOn)
  let U := Ioo (a-g) (a-g/4)
  have hu : 0 < volume U := by
    rw [show U = Ioo (a-g) (a-g/4) from rfl, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have du : Disjoint (⋃ i, B i) U := by
    apply Set.disjoint_left.mpr
    intro x hx hu'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz,hxz⟩ := near i hi
    have hmin : a ≤ p.piece t i z := minimal (p.piece_mem t i hz)
    rw [Real.dist_eq,abs_lt] at hxz
    linarith [hxz.1,hu'.2]
  have sub : (⋃ i, B i) ∪ U ⊆ A := by
    rintro x (hx|hx)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨z,hz,hxz⟩ := near i hi
      exact mem_thickening_iff.mpr ⟨_,p.piece_mem t i hz,by linarith⟩
    · refine mem_thickening_iff.mpr ⟨a,ha,?_⟩
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hx.1,hx.2]
  have bound : volume ((⋃ i, B i) ∪ U) ≤ volume A := measure_mono sub
  rw [measure_union du measurableSet_Ioo, eq] at bound
  have fin : volume A ≠ ⊤ :=
    ((p.compact_image t).isBounded.thickening.measure_lt_top).ne
  exact (ENNReal.lt_add_right fin hu.ne').not_ge bound

end CornerProjection.Ratio
