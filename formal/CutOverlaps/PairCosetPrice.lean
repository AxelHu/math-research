import CutOverlaps.PairCosetWords

/-! A polynomial count bound for the initial rotation record, including
finite extensions of abelian groups. No independence is used. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

open Finset

variable {A M F Z : Type*} [Monoid M] [CommMonoid Z] {f : A → M}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [Fintype F]

namespace CommutingSteps
variable (q : CommutingSteps f F Z) (p : Process A)

include q
theorem price (n : ℕ) :
    entropyOf p (productLabel f n) ≤
      Real.log (Fintype.card F) / Real.log 2 +
      (Fintype.card (F × A) : ℝ) * (Real.log (n+1) / Real.log 2) := by
  let I := F × (F × A → Fin (n+1))
  have all : Lists (productLabel f n) (trivialCells A) (Fintype.card I) := by
    intro _
    let cell := fun i : I => {y | multiply f n y = q.decode n i}
    refine ⟨Finset.univ.image cell,Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
    intro y _
    refine Finset.mem_image.mpr ⟨(q.state n y,Similarity.tally n (q.marks y)),mem_univ _,?_⟩
    ext x
    rw [product_eq]
    exact Iff.of_eq (congrArg (fun z => multiply f n x = z) (q.decode_word n y).symm)
  have size : Fintype.card I = Fintype.card F * (n+1)^Fintype.card (F × A) := by
    dsimp only [I]
    rw [Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin]
  letI : Nonempty F := ⟨q.start⟩
  have pos : 0 < Fintype.card I := Fintype.card_pos
  refine (all.price p.law pos MeasurableSet.univ).trans_eq ?_
  rw [MeasureTheory.probReal_univ,one_mul,bits,size]
  push_cast
  rw [one_div,Real.log_inv,neg_neg,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,add_div,mul_div_assoc]

theorem zero : rateOf f p = 0 := by
  have fee : Tendsto (fun n : ℕ => Real.log (Fintype.card F) / Real.log 2 / n)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := fee.add (Similarity.negligible (Fintype.card (F × A)))
  rw [zero_add] at lim
  refine le_antisymm ?_ (ge_of_tendsto (rate_limit f p)
    (Eventually.of_forall fun _ => div_nonneg
      (Cells.entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)))
  refine le_of_tendsto_of_tendsto (rate_limit f p) lim (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [←add_div]
  exact div_le_div_of_nonneg_right (q.price p n) (Nat.cast_nonneg _)

end CommutingSteps

end CutOverlaps.Dictionary.MetricCode
