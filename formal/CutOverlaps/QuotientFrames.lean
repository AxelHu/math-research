import CutOverlaps.QuotientPerturb

/-! Full and coordinate-deleted cells, all retaining the
transverse reading. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Finset Cells

namespace Raster
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (R : Raster Ω I) (J : Cells Ω) (M : ℝ) (k : ℕ)

def full := J.pair (R.cells k M univ)
def omitCoord (i : I) := J.pair (R.cells k M (univ.erase i))

theorem restrict {S T : Finset I} (sub : S ⊆ T) :
    (R.cells k M T).refines (R.cells k M S) :=
  fun _ _ h => R.same.mpr (fun i hi => (R.same.mp h) i (sub hi))

theorem loomis (μ : Measure Ω) [IsProbabilityMeasure μ] {G : Set Ω} (mg : MeasurableSet G) :
    ((Fintype.card I:ℝ)-1)*cost μ G (R.full J M k) + cost μ G J ≤
      ∑ i, cost μ G (R.omitCoord J M k i) := by
  let X (i : I) := R.cells k M {i}
  apply delete_bound μ mg X _ _ J
  · exact fst _ _
  · intro i
    exact (snd _ _).trans (R.restrict M k (subset_univ _))
  · intro i
    exact fst _ _
  · intro i j ne
    refine (snd _ _).trans (R.restrict M k ?_)
    exact singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,mem_univ _⟩)
  intro i x y hy
  refine ⟨hy.1.1,R.same.mpr ?_⟩
  intro j _
  by_cases eq : j = i
  · exact R.same.mp hy.2 _ (mem_singleton.mpr eq)
  exact R.same.mp hy.1.2 _ (mem_erase.mpr ⟨eq,mem_univ _⟩)
end Raster

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : Set Ω} (mg : MeasurableSet G)

include mg in
theorem cost_conflict (R : Raster Ω I) (J : Cells Ω) (M : ℝ) (k : ℕ)
    {a b t fee : ℝ}
    (transv : μ.real G * (b*k) ≤ cost μ G J)
    (total : μ.real G * (a*k) ≤ cost μ G (R.full J M k))
    (deleted : ∀ i, cost μ G (R.omitCoord J M k i) ≤ μ.real G * (t*k) + fee) :
    μ.real G * ((((Fintype.card I:ℝ)-1)*a+b-Fintype.card I*t)*k) ≤
      Fintype.card I * fee := by
  have nn : 0 ≤ (Fintype.card I:ℝ)-1 :=
    sub_nonneg.mpr (by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := I))))
  have h := (R.loomis J M k μ mg).trans (sum_le_sum (s := univ) (fun i _ => deleted i))
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  linarith only [h,transv,mul_le_mul_of_nonneg_left total nn]

end CutOverlaps.Dictionary.Past.Quotient
