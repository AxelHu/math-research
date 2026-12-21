import CutOverlaps.ExperimentSplit
import CutOverlaps.Selection

/-! The first sampled word has its original law after all later
cuts and conditioning on any event that reads only the later letters.
No ordering among those later cuts is needed. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Avoid
open Grid

variable {A : Type*} [MeasurableSpace A] {m : ℕ} {c : ℕ → ℤ}

structure FirstCut (c : ℕ → ℤ) (m k : ℕ) : Prop where
  initial : c 0 = m
  rest : ∀ i, 0 < i → i < k → (m:ℤ) ≤ c i

theorem free_prefix (p : Process A) {T : Set (Word A m)} (mT : MeasurableSet T)
    (k : ℕ) (cuts : FirstCut c m (k+1))
    {R : Set (Path A)} (mR : MeasurableSet R) (tail : later m R) :
    p.reference c (k+1) (R ∩ block 0 m ⁻¹' T) =
      p.reference c (k+1) R * p.law (block 0 m ⁻¹' T) := by
  have mt := measurable_block 0 m mT
  induction k generalizing R with
  | zero =>
    have atTail : splice (A := A) m ⁻¹' R = univ ×ˢ R := by
      ext ⟨x,y⟩
      change splice m (x,y) ∈ R ↔ x ∈ univ ∧ y ∈ R
      simp only [mem_univ,true_and]
      refine tail _ _ fun i hi => ?_
      simp only [splice,not_lt.mpr hi,if_false]
    have cut : splice (A := A) m ⁻¹' (R ∩ block 0 m ⁻¹' T) =
        (block 0 m ⁻¹' T) ×ˢ R := by
      rw [preimage_inter,atTail]
      ext ⟨x,y⟩
      change ((x ∈ univ ∧ y ∈ R) ∧ block 0 m (splice m (x,y)) ∈ T) ↔
        block 0 m x ∈ T ∧ y ∈ R
      rw [before_splice]
      simp [and_comm]
    rw [Process.reference,Process.reference,cuts.initial,
      Measure.map_apply (measurable_splice _) (mR.inter mt),cut,
      Measure.map_apply (measurable_splice _) mR,atTail,Measure.prod_prod,Measure.prod_prod,
      measure_univ,one_mul,mul_comm]
  | succ k ih =>
    let j := c (k+1)
    have after : (m:ℤ) ≤ j := cuts.rest _ (by omega) (by omega)
    have prior : FirstCut c m (k+1) :=
      ⟨cuts.initial,fun i hi hi' => cuts.rest i hi (by omega)⟩
    rw [Process.reference,Measure.map_apply (measurable_splice _) (mR.inter mt),
      Measure.map_apply (measurable_splice _) mR,
      Measure.prod_apply_symm (measurable_splice _ (mR.inter mt)),
      Measure.prod_apply_symm (measurable_splice _ mR),
      ←lintegral_mul_const _ (measurable_measure_prodMk_right (measurable_splice _ mR))]
    refine lintegral_congr fun y => ?_
    let S := (fun x => (x,y)) ⁻¹' (splice j ⁻¹' R)
    have hs : MeasurableSet S :=
      (measurable_id.prodMk measurable_const) (measurable_splice _ mR)
    have laterS : later m S := by
      intro x z hz
      apply tail
      intro i hi
      by_cases h : i < j
      · simp only [splice,h,if_true,hz i hi]
      · simp only [splice,h,if_false]
    have eq : (fun x => (x,y)) ⁻¹' (splice j ⁻¹' (R ∩ block 0 m ⁻¹' T)) =
        S ∩ block 0 m ⁻¹' T := by
      ext x
      change (splice j (x,y) ∈ R ∧ block 0 m (splice j (x,y)) ∈ T) ↔
        splice j (x,y) ∈ R ∧ block 0 m x ∈ T
      have same : block 0 m (splice j (x,y)) = block 0 m x := by
        funext i
        have e : (0:ℤ) + i.val < j := by omega
        simp only [block,splice,Nat.cast_zero,e,if_true]
      rw [same]
    exact (congrArg (p.reference c (k+1)) eq).trans (ih prior hs laterS)

end CutOverlaps.Avoid
