import CutOverlaps.HeavyFibre
import CutOverlaps.SpatialCells
import CutOverlaps.CodingAccuracy

/-! Count all possible heavy children near an input point with
a constant depending only on the spatial radius and dimension. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Angles
open Cells Components Phase

theorem list_cost {I J : Type*} (S : Finset I) (f : I → Finset J) {w c : ℝ}
    (nn : 0 ≤ w) (bound : ∀ i ∈ S, (f i).card * w ≤ c) :
    (S.biUnion f).card * w ≤ S.card * c := by
  have le : ((S.biUnion f).card : ℝ) ≤ ∑ i ∈ S, ((f i).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := S) (t := f))
  refine (mul_le_mul_of_nonneg_right le nn).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum bound).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

variable {A I : Type*} [MeasurableSpace A] [Fintype I]

theorem heavy_near (p : Process A) (d : Coding A I) (u L C : ℕ)
    (y : Path A) (t : ℝ) :
    ∃ S : Finset (Set (Path A)), S.card * tolerance t ≤ boxes I C ∧
      ∀ z ∈ heavy p.law (d.cell 0 (u+L)) (d.cell 0 u) t,
        d.within y z (C*period u) → (d.cell 0 (u+L)).atPoint z ∈ S := by
  obtain ⟨U,count,meas,cover⟩ := spatial_cells d u C y
  let f := children p.law (d.cell 0 (u+L)) t
  refine ⟨U.biUnion f,?_,?_⟩
  · have all : ∀ V ∈ U, (f V).card * tolerance t ≤ 1 :=
      fun V hV => child_count p.law _ _ _ (meas _ hV)
    exact (list_cost U f (tolerance_pos _).le all).trans
      (by rw [mul_one]; exact_mod_cast count)
  intro z hz near
  exact Finset.mem_biUnion.mpr ⟨_,cover z near,heavy_child hz⟩

end CutOverlaps.Angles
