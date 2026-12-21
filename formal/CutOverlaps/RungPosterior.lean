import CutOverlaps.RungBill

/-! The same upper bound applies directly to the
actual integer-clock tail in the Euclidean gauge. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Transfer

def absolute (B l : ℕ) (E : Finset ℕ) : Finset ℤ :=
  (expand B l E).image (fun k : ℕ => (k:ℤ))

theorem size (B l : ℕ) (E : Finset ℕ) :
    (absolute B l E).card ≤ E.card*(l+B+1) :=
  card_image_le.trans (expand_card B l E)

namespace Board

variable {K : Type*} [Fintype K] {p : Law (Space K)} (q : Board p)

theorem integer (E : Finset ℕ) (l : ℕ) (U : Finset ℤ)
    (far : ∀ h ∈ U, h ∉ translated (absolute (width K) l E) q.L) :
    ∑ h ∈ U, (Dyadic.euclidean K).ordinary p h ≤ q.bill E l := by
  let T := U.filter (0 ≤ ·)
  have inj : Set.InjOn Int.toNat T := by
    intro i hi j hj eq
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    omega
  have good : ∀ h ∈ T.image Int.toNat, h+q.L ∉ expand (width K) l E := by
    intro h hh bad
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
    obtain ⟨ku,kn⟩ := mem_filter.mp hk
    exact far k ku (mem_image.mpr ⟨((k.toNat+q.L:ℕ):ℤ),mem_image.mpr
      ⟨k.toNat+q.L,bad,rfl⟩,by omega⟩)
  have pay := q.partial_sum _ E l good
  rw [sum_image inj] at pay
  refine le_trans (le_of_eq ?_) pay
  unfold T
  rw [sum_filter]
  refine sum_congr rfl fun h _ => ?_
  split
  · rename_i pos
    rw [Int.toNat_of_nonneg pos]
  rename_i neg
  simp only [Dyadic.Chart.ordinary,Dyadic.dispersion,Dyadic.express,if_neg neg,sum_const_zero]

theorem posterior (E : Finset ℕ) (l : ℕ) :
    (Odds.loss K).gauge.tail p (translated (absolute (width K) l E) q.L) ≤ q.bill E l := by
  unfold Gauge.tail
  refine Real.tsum_le_of_sum_le (fun h => ?_) ?_
  · split
    · exact le_rfl
    exact Dyadic.nn_dispersion _ _ _
  intro U
  let S := translated (absolute (width K) l E) q.L
  have charged := q.integer E l (U.filter (· ∉ S)) (fun _ h => (mem_filter.mp h).2)
  rw [sum_filter] at charged
  refine le_trans (le_of_eq (sum_congr rfl fun h _ => ?_)) charged
  rw [ite_not]
  rfl

end Board
end CutOverlaps.Dictionary.Transfer
