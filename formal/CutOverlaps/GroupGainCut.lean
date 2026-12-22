import CutOverlaps.WordScreen

/-! The original replacement law factors at a new deterministic cut.
Prefix probabilities are read from the same path law at every word
length, so the proof also allows repeated cuts and empty pieces. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.GroupGain
open Angles

variable {U : Type*}

theorem stitch_slice {j l : ℕ} (h : j ≤ l) (d : ℕ) (x y z : Path U) :
    stitch l j (block 0 l x,block 0 (l-j) y) = block d l z ↔
      block 0 j x = block d j z ∧ block 0 (l-j) y = block (d+j) (l-j) z := by
  constructor
  · intro e
    constructor
    · funext i
      have a := congrFun e ⟨i.val,i.isLt.trans_le h⟩
      simpa only [stitch,dif_pos i.isLt] using a
    · funext i
      have a := congrFun e ⟨j+i.val,by omega⟩
      simp only [stitch,dif_neg (show ¬j+i.val < j by omega),block] at a
      simpa [block,add_assoc] using a
  · rintro ⟨hx,hy⟩
    funext i
    by_cases hi : i.val < j
    · rw [stitch,dif_pos hi]
      exact congrFun hx ⟨i.val,hi⟩
    · rw [stitch,dif_neg hi]
      have a := congrFun hy ⟨i.val-j,by omega⟩
      refine a.trans ?_
      simp only [block]
      congr 1
      omega

variable [MeasurableSpace U] [MeasurableSingletonClass U] (p : Process U)

theorem last_weight (pos : ℕ → ℕ) (k d l : ℕ) (h : pos k ≤ l) (z : Path U) :
    pieces p l pos (k+1) {block d l z} =
      pieces p (pos k) pos k {block d (pos k) z} *
        marginal p (l-pos k) {block (d+pos k) (l-pos k) z} := by
  have pre :
      (stitch l (pos k) ∘ Prod.map (block 0 l) (block 0 (l-pos k))) ⁻¹'
        {block d l z} =
      (block 0 (pos k) ⁻¹' {block d (pos k) z}) ×ˢ
        (block 0 (l-pos k) ⁻¹' {block (d+pos k) (l-pos k) z}) := by
    ext ⟨x,y⟩
    exact stitch_slice h d x y z
  rw [pieces,←pieces_at p 0 l pos k,marginal,
    Measure.map_prod_map _ _ (measurable_block _ _) (measurable_block _ _),
    Measure.map_map (stitch_measurable _ _)
      ((measurable_block _ _).prodMap (measurable_block _ _)),
    Measure.map_apply ((stitch_measurable _ _).comp
      ((measurable_block _ _).prodMap (measurable_block _ _))) (measurableSet_singleton _),
    pre,Measure.prod_prod,←pieces_at p 0 (pos k) pos k,
    Measure.map_apply (measurable_block _ _) (measurableSet_singleton _),
    Measure.map_apply (measurable_block _ _) (measurableSet_singleton _)]

end CutOverlaps.GroupGain
