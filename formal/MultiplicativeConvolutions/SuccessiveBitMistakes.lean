import MultiplicativeConvolutions.UncoveredGridPrediction
import MultiplicativeConvolutions.DyadicShiftPermutation

/-! At a single dyadic step, choose the parent shift by inverting
the doubling permutation. The expected error is bounded by the
actual matching cover and a dimension/denominator boundary cost. -/
noncomputable section
namespace MultiplicativeConvolutions.SuccessiveBitMistakes
open MeasureTheory Set
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.StoppedWeightDisclosure
open MultiplicativeConvolutions.UncoveredGridPrediction
open MultiplicativeConvolutions.DyadicShiftPermutation
open MultiplicativeConvolutions.ExchangeShiftGeometry
open scoped Classical BigOperators

variable {A : Type*} [Fintype A]
theorem sum_mistake_mass {q D : ℕ} (p : A→ℝ) (hp : ∀ x,0≤p x) (h1 : ∑ x,p x=1)
    (covered : A→Prop) (mistake : Fin q→A→Prop) [DecidablePred covered] [∀ i,DecidablePred (mistake i)]
    (hGood : ∀ x,¬covered x→0<p x→(Finset.univ.filter (fun i=>mistake i x)).card≤D) :
    (∑ i,∑ x,if mistake i x then p x else 0)≤
      (q:ℝ)*(∑ x,if covered x then p x else 0)+D := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ x,((q:ℝ)*(if covered x then p x else 0)+(D:ℝ)*p x) := by
      apply Finset.sum_le_sum
      intro x _
      have hcnt : (∑ i,if mistake i x then p x else 0)=
        ((Finset.univ.filter (fun i=>mistake i x)).card:ℝ)*p x := by
        rw [←Finset.sum_filter]; simp
      rw [hcnt]
      by_cases hc : covered x
      · rw [if_pos hc]
        have ht : (Finset.univ.filter (fun i=>mistake i x)).card≤q := Finset.card_filter_le _ _ |>.trans_eq (by simp)
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (hp x)).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg D) (hp x)))
      · rw [if_neg hc,mul_zero,zero_add]
        rcases (hp x).eq_or_lt with hz|hz
        · simp [←hz]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hGood x hc hz) (hp x)
    _ = _ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,h1,mul_one]

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

set_option maxHeartbeats 900000 in
theorem original_mistake_mass (v : State I) (cal : Flat V) (k : I→ℕ) (n d a : ℝ)
    (hd : 0<d) (ha : 0<a) (q : ℕ) (hq : Odd q) (hSmall : 4*d<1/(q:ℝ)) :
    let X := translatedPrefixCenter P C v n 0 (k:=k)
    let p := stoppedPrefixWeight μ g k cal
    let f := matchedPermutation P C μ g n (d/a) (1/a) k v cal
    let ok := fun w=>f w=w ∧ 0<p w
    let parent (i : Fin q) := (((doubleShift q hq).symm i).val:ℝ)/q
    let tag (i : Fin q) := fun w=>(countCode cal w,fun j=>⌊a*X w j+parent i⌋)
    let child (i : Fin q) := fun w=>shiftLabel q i (fun j=>2*a*X w j)
    (∑ i,∑ w,if child i w ≠ child i (rep (tag i) ok (tag i w)) then p w else 0) ≤
      (q:ℝ)*originalCoverAt P C μ g n (d/a) (1/a) k (v,cal)+Fintype.card J := by
  intro X p f ok parent tag child
  change _ ≤ (q:ℝ)*(∑ w, if f w≠w then p w else 0)+Fintype.card J
  apply sum_mistake_mass (D:=Fintype.card J) p (fun _=>ENNReal.toReal_nonneg) (stoppedPrefixWeight_sum μ g k cal)
    (fun w=>f w≠w) (fun i w=>child i w≠child i (rep (tag i) ok (tag i w)))
  intro x hx hp
  have ho : ok x := ⟨not_ne_iff.mp hx,hp⟩
  have hq₀ : 0<q := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
  apply le_trans _ (bad_boundary_shifts q hq₀ (fun j=>2*a*X x j) (2*d) (by positivity) (by linarith))
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
  intro hS
  apply (Finset.mem_filter.mp hi).2
  exact actual_parent_prediction P C μ g v cal k n d a hd ha (fun _=>parent i) (fun _=>(i.val:ℝ)/q) x ho (congrFun hS)

end MultiplicativeConvolutions.SuccessiveBitMistakes
