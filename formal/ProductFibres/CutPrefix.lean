import ProductFibres.LayerAllocation

/-! Cutting a common initial interval from a finite ordered partition.
When the cut passes through a tied group, remove the same fraction
from each member of that group. -/
noncomputable section
namespace ProductFibres.Layers
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]

theorem cut_prefix (order : I → ℕ) (width : I → ℝ)
    (hw : ∀ i, 0 ≤ width i) (hs : (∑ i, width i) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ∃ g : I → ℝ, (∀ i, 0 ≤ g i) ∧ (∀ i, g i ≤ width i) ∧
      (∑ i, g i) = δ ∧ ∀ i, g i < width i → elapsed order g i = δ := by
  classical
  let A := univ.filter fun i => δ ≤ elapsed order width i
  have hA : A.Nonempty := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ order univ_nonempty
    have he : elapsed order width i = 1 := by
      refine Eq.trans ?_ hs
      apply sum_congr rfl
      exact fun j hj => if_pos (hi j hj)
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hδ'.trans_eq he.symm⟩⟩
  obtain ⟨p,hp,hfirst⟩ := exists_min_image A order hA
  let left := fun j => if order j < order p then width j else 0
  let right := fun j => if order j ≤ order p then width j else 0
  have hb : δ ≤ ∑ j, right j := (mem_filter.mp hp).2
  have ha : (∑ j, left j) ≤ δ := by
    let B := univ.filter fun j => order j < order p
    by_cases he : B.Nonempty
    · obtain ⟨q,hq,hmax⟩ := exists_max_image B order he
      have hqp := (mem_filter.mp hq).2
      have heq : (∑ j, left j) = elapsed order width q := by
        apply sum_congr rfl
        intro j hj
        have hiff : order j < order p ↔ order j ≤ order q :=
          ⟨fun h => hmax j (mem_filter.mpr ⟨hj,h⟩),fun h => h.trans_lt hqp⟩
        simp only [left,hiff]
      rw [heq]
      by_contra! h
      exact (not_le.mpr hqp) (hfirst q (mem_filter.mpr ⟨mem_univ _,h.le⟩))
    · have hz (j : I) : left j = 0 := if_neg fun hj => he
        ⟨j,mem_filter.mpr ⟨mem_univ j,hj⟩⟩
      rw [sum_eq_zero fun j _ => hz j]
      exact hδ
  let a := ∑ j, left j
  let b := ∑ j, right j
  have ht : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a + t*b = δ := by
    change a ≤ δ at ha
    change δ ≤ b at hb
    rcases (ha.trans hb).eq_or_lt with eq|lt
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    · have hpos := sub_pos.mpr lt
      refine ⟨(δ-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) hpos.le,
        (div_le_one hpos).mpr (by linarith),?_⟩
      field_simp
      ring
  obtain ⟨t,ht,ht',he⟩ := ht
  let g := fun j => (1-t)*left j + t*right j
  have hg (j : I) : g j = if order j < order p then width j else
      if order j = order p then t*width j else 0 := by
    rcases lt_trichotomy (order j) (order p) with lt|eq|gt
    · simp only [g,left,right,if_pos lt,if_pos lt.le]
      ring
    · simp [g,left,right,eq]
    · simp [g,left,right,gt.not_gt,gt.not_ge,gt.ne']
  have hg' : (∑ j, g j) = δ := by
    unfold g
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact he
  refine ⟨g,?_,?_,hg',?_⟩
  · intro i
    rw [hg]
    split_ifs
    · exact hw i
    · exact mul_nonneg ht (hw i)
    · exact le_rfl
  · intro i
    rw [hg]
    split_ifs
    · exact le_rfl
    · exact mul_le_of_le_one_left (hw i) ht'
    · exact hw i
  · intro i hi
    have hpi : order p ≤ order i := by
      by_contra! h
      rw [hg,if_pos h] at hi
      exact lt_irrefl _ hi
    unfold elapsed
    refine Eq.trans ?_ hg'
    apply sum_congr rfl
    intro j _
    by_cases hj : order j ≤ order i
    · exact if_pos hj
    · have hjp := hpi.trans_lt (lt_of_not_ge hj)
      rw [if_neg hj,hg,if_neg hjp.not_gt,if_neg hjp.ne']

end ProductFibres.Layers
