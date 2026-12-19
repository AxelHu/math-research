import MultiplicativeConvolutions.MiddleJumpGeometry
import MultiplicativeConvolutions.OriginalMiddleMatching
import MultiplicativeConvolutions.RightAssociatedExchange

/-! The probability of a jump under the lifted exchange is precisely
the middle-cover mass. No independence assumption on the cut lengths. -/
noncomputable section
namespace MultiplicativeConvolutions.MatchedMiddleJumpScore
open MeasureTheory Set
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ConcatenatedPrefixProduct
open MultiplicativeConvolutions.CalendarMiddleGeometry
open MultiplicativeConvolutions.MiddleJumpGeometry
open MultiplicativeConvolutions.MiddlePrefixExchange
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.MeasurableMaximalExchange
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.TransverseProjectionFamily
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (s b : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,V i→ℝ)
  (hMap : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)


omit [Fintype J] in
theorem annulus_rescale (R d M : ℝ) (z : J→ℝ)
    (hz : z∈boxAnnulus (d / Real.exp R) (M / Real.exp R)) :
    Real.exp R • z ∈ boxAnnulus d M := by
  have h := Real.exp_pos R
  constructor
  · intro j
    simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h,mul_comm (Real.exp R)] using
      (le_div_iff₀ h).mp (hz.1 j)
  · obtain ⟨j,hj⟩ := hz.2
    exact ⟨j,by simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h,mul_comm (Real.exp R)] using
      (div_le_iff₀ h).mp hj⟩

omit [Fintype J] in
theorem zero_not_annulus (d M : ℝ) (hd : 0<d) : (0 : J→ℝ)∉boxAnnulus d M := by
  rintro ⟨_,j,h⟩
  simp only [Pi.zero_apply,abs_zero,not_le.mpr hd] at h

set_option maxHeartbeats 1500000 in
include hMap hs in
omit [Fintype J] in
theorem matched_long_score (t n R d M : ℝ) (hd : 0<d)
    (v : State I) (cal : Flat V) (hc : supportedCalendar μ g cal) (r : I→ℕ) :
    let k := calCut e hδ hE t (fun i=>(v i).1) cal
    let v₁ := nextCalState e σ hδ hE t v cal
    let cal₁ := rest k cal
    let l := calCut e hδ hE n (fun i=>(v₁ i).1) cal₁
    let f := matchedPermutation P C μ g n (d/Real.exp R) (M/Real.exp R) l v₁ cal₁
    let L := fun i=>k i+(l i+r i)
    let A := translatedPrefixCenter P C v (n+R) t (k:=L)
    let p := stoppedPrefixWeight μ g L cal
    (∑ uv∈Finset.univ.filter (fun uv : Prefix L (fun i=>Fin (m i)) × Prefix L (fun i=>Fin (m i))=>A uv.1-A uv.2∈boxAnnulus d M),
        permCoupling p (rightMiddlePermutation k l r f) uv.1 uv.2)=
      originalCoverAt P C μ g n (d/Real.exp R) (M/Real.exp R) l (v₁,cal₁) := by
  intro k v₁ cal₁ l f L A p
  rw [permCoupling_score p (rightMiddlePermutation k l r f) (fun x y=>A x-A y∈boxAnnulus d M)]
  let Y := Prefix l (fun i=>Fin (m i))
  let F : Y→ℝ := fun y=>if f y≠y then 1 else 0
  trans ∑ w,p w*F ((threeSplit k l r w).2.1)
  · apply Finset.sum_congr rfl
    intro w _
    obtain ⟨⟨x,y,z⟩,rfl⟩ := (threeSplit k l r).symm.surjective w
    rw [rightMiddlePermutation_symm_apply,Equiv.apply_symm_apply]
    by_cases hp : p ((threeSplit k l r).symm (x,y,z))=0
    · simp [hp]
    have hWeight := three_stoppedPrefixWeight μ g k l r cal x y z
    change p ((threeSplit k l r).symm (x,y,z)) = _ at hWeight
    have hp' := hWeight ▸ hp
    have hx := (mul_ne_zero_iff.mp hp').1
    have hy := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp').2).1
    have hc₁ := supportedCalendar_tail μ g cal k hc
    have hy' : stoppedPrefixWeight μ g l cal₁ (f y)≠0 := by
      rw [matchedPermutation_weight]; exact hy
    by_cases hf : f y=y
    · simp [hf,F,zero_not_annulus d M hd]
    have hG := graphExchange_edge (middleGraph P C μ g n (d/Real.exp R) (M/Real.exp R) l v₁ cal₁) y hf
    have hAnn := (of_decide_eq_true hG).2.2
    have hGeom := middle_scaled_projected_difference C g s b e σ hMap hs hδ hE P t n R v cal r
      x y (f y) z (positive_stoppedPrefix_matches μ g cal hc x hx)
      (positive_stoppedPrefix_matches μ g cal₁ hc₁ y hy) (positive_stoppedPrefix_matches μ g cal₁ hc₁ _ hy')
    have hLong : A ((threeSplit k l r).symm (x,y,z))-A ((threeSplit k l r).symm (x,f y,z))∈boxAnnulus d M := by
      rw [show A ((threeSplit k l r).symm (x,y,z))-A ((threeSplit k l r).symm (x,f y,z))=_ from hGeom]
      exact annulus_rescale R d M _ hAnn
    simp only [if_pos hLong,F,if_pos hf,mul_one]
  · rw [productWeighted_middle]
    unfold originalCoverAt
    apply Finset.sum_congr rfl
    intro y _
    change _ = if f y≠y then _ else 0
    by_cases h : f y=y <;> simp [F,h,cal₁]

end MultiplicativeConvolutions.MatchedMiddleJumpScore
