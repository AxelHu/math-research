import CutOverlaps.PairCosetPrice
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! In a rotation quotient with an abelian normal subgroup of finite
index, neither the product nor its joint label with the letter counts
has positive entropy rate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A G : Type*} [Group G] (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    (f : A → G)

def quotientSteps : CommutingSteps f (G ⧸ H) H := by
  let rep := fun a : G ⧸ H => if a = 1 then 1 else a.out
  let step := fun i a => i * QuotientGroup.mk' H (f a)
  have right (i : G ⧸ H) : QuotientGroup.mk' H (rep i) = i := by
    by_cases hi : i = 1
    · rw [hi,show rep 1 = 1 from if_pos rfl,map_one]
    exact (congrArg (QuotientGroup.mk' H) (show rep i = i.out from if_neg hi)).trans
      (QuotientGroup.out_eq' i)
  have good (i : G ⧸ H) (a : A) : (rep i * f a) / rep (step i a) ∈ H := by
    rw [←QuotientGroup.eq_iff_div_mem]
    change QuotientGroup.mk' H _ = QuotientGroup.mk' H _
    rw [map_mul,right,right]
  refine ⟨1,step,fun k => ⟨_,good k.1 k.2⟩,fun z i => z.val * rep i,?_,?_⟩
  · change (1 : G) * rep 1 = 1
    rw [one_mul]
    exact if_pos rfl
  intro z i a
  change (z.val * rep i) * f a =
    (z.val * ((rep i * f a) / rep (step i a))) * rep (step i a)
  rw [mul_assoc,mul_assoc,div_mul_cancel]

variable [Finite (G ⧸ H)] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  [Nonempty A] (p : Process A)

include H in
theorem coset_rate : rateOf f p = 0 := by
  letI := Fintype.ofFinite (G ⧸ H)
  exact (quotientSteps H f).zero p

include H in
theorem coset_tally :
    Tendsto (fun n : ℕ => entropyOf p ((productLabel f n).pair (Similarity.counts A n)) / n)
      atTop (𝓝 0) := by
  have lim := (rate_limit f p).add (Similarity.negligible (Fintype.card A))
  rw [coset_rate H,zero_add] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · exact fun n => div_nonneg (entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg n)
  intro n
  dsimp only
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact (entropy_two p (fun _ _ e => e)).trans (add_le_add le_rfl (Similarity.price p n))


end CutOverlaps.Dictionary.MetricCode
