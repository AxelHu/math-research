import CutOverlaps.PastAlarm

/-! At a fixed past, the label may use the entire future. Split
the possible futures by the label it would produce. For any one
label the test is the same for all such futures. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells Finset
variable {A K : Type*} [MeasurableSpace A] [Fintype K]
    (p : Process A) (C : Cells (Path A)) (L : Path A → K → Fin 7)

def futureOnly := ∀ x y : Path A, C.atPoint (splice 0 (x,y)) = C.atPoint y

omit [Fintype K] in
theorem equal_past {S : Set (Path A)} (ms : MeasurableSet[complete L] S)
    (x y z : Path A) (same : L (splice 0 (x,y)) = L (splice 0 (x,z))) :
    splice 0 (x,y) ∈ S ↔ splice 0 (x,z) ∈ S := by
  obtain ⟨T,_,rfl⟩ := ms
  have eq (i : ℕ) :
      block 0 i (MobiusOverlaps.Cuts.shift (-(i:ℤ)) (splice 0 (x,y))) =
      block 0 i (MobiusOverlaps.Cuts.shift (-(i:ℤ)) (splice 0 (x,z))) := by
    funext j
    simp only [block,MobiusOverlaps.Cuts.shift,splice,Nat.cast_zero,zero_add,
      if_pos (show (j.val:ℤ) + -(i:ℤ) < 0 by omega)]
  simp only [Set.mem_preimage,eq,same]

theorem fixed_past (future : futureOnly C) {D : ℝ} (pos : 0 < D) (x : Path A) :
    D * p.law.real {y | splice 0 (x,y) ∈ caught C (alarm (complete L) p.law C D)}
      ≤ Fintype.card (K → Fin 7) := by
  let T := alarm (complete L) p.law C D
  let S (u : K → Fin 7) := {y | splice 0 (x,y) ∈ caught C T ∧ L (splice 0 (x,y)) = u}
  have paid (u : K → Fin 7) : D * p.law.real (S u) ≤ 1 := by
    by_cases h : (S u).Nonempty
    · obtain ⟨z,hz,hL⟩ := h
      refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) pos.le).trans
        (alarm_budget (complete L) p.law C D (splice 0 (x,z)))
      rintro y ⟨hy,hyL⟩
      change splice 0 (x,y) ∈ T (C.atPoint (splice 0 (x,y))) at hy
      rw [future] at hy
      exact (equal_past L (alarm_known _ _ _ _ _) x y z (hyL.trans hL.symm)).mp hy
    rw [Set.not_nonempty_iff_eq_empty.mp h,measureReal_empty,mul_zero]
    exact zero_le_one
  have incl : {y | splice 0 (x,y) ∈ caught C T} ⊆ ⋃ u ∈ univ, S u :=
    fun y hy => Set.mem_iUnion₂.mpr ⟨_,mem_univ _,hy,rfl⟩
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono incl (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)) pos.le).trans ?_
  rw [mul_sum]
  apply (sum_le_sum fun u _ => paid u).trans
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one]

end CutOverlaps.Dictionary.Past
