import MultiplicativeConvolutions.ActualAffineCalendarCoding

/-! The actual longer first passage has exactly the shorter cut plus
the first passage of the refreshed calendar at the residual depth. -/
noncomputable section
namespace MultiplicativeConvolutions.FirstCutComposition

open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open scoped Classical BigOperators

theorem elapsed_add_tail {A : Type*} (d : A→ℝ) (x : ℕ→A) (k n : ℕ) :
    elapsed d x (k+n)=elapsed d x k+elapsed d (fun j=>x (k+j)) n := by
  unfold elapsed
  rw [Finset.sum_range_add]

theorem firstCut_add_residual {A : Type*} (d : A→ℝ) {δ : ℝ}
    (hδ : 0<δ) (hD : ∀ a,δ≤d a) (x : ℕ→A) (t u : ℝ) (hu : 0≤u) :
    let k := firstCut d hδ hD x t
    firstCut d hδ hD x (t+u)=
      k+firstCut d hδ hD (fun j=>x (k+j)) (t+u-elapsed d x k) := by
  intro k
  let l := firstCut d hδ hD (fun j=>x (k+j)) (t+u-elapsed d x k)
  let L := firstCut d hδ hD x (t+u)
  change L=k+l
  have h₁ : L≤k+l := by
    apply Nat.find_min' (exists_cut d hδ hD x (t+u))
    rw [elapsed_add_tail]
    have h := firstCut_reaches d hδ hD (fun j=>x (k+j)) (t+u-elapsed d x k)
    linarith only [h]
  by_contra! he
  have hL : t+u≤elapsed d x L := firstCut_reaches d hδ hD x (t+u)
  have hLt : L<k+l := lt_of_le_of_ne h₁ he
  by_cases hK : L<k
  · have h := firstCut_earlier d hδ hD x t hK
    linarith only [h,hL,hu]
  · have hj : L-k<l := by omega
    have h := firstCut_earlier d hδ hD (fun j=>x (k+j)) (t+u-elapsed d x k) hj
    rw [←Nat.add_sub_of_le (le_of_not_gt hK),elapsed_add_tail] at hL
    linarith only [h,hL]

variable {I : Type*} {V : I→Type*} [∀ i,MeasurableSpace (V i)]

omit [∀ i,MeasurableSpace (V i)] in
theorem calCut_add (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
    (t u : ℝ) (hu : 0≤u) (c₀ : State I) (c : Flat V) :
    let k := calCut e hδ hE t (fun i=>(c₀ i).1) c
    let next := nextCalState e σ hδ hE t c₀ c
    ∀ i,calCut e hδ hE (t+u) (fun j=>(c₀ j).1) c i =
      k i+calCut e hδ hE u (fun j=>(next j).1) (rest k c) i := by
  intro k next i
  have h := firstCut_add_residual (e i) hδ (hE i) (fun j=>c (i,j)) (t-(c₀ i).1) u hu
  have h₁ : (t-(c₀ i).1)+u=t+u-(c₀ i).1 := by ring
  have h₂ : (t-(c₀ i).1)+u-elapsed (e i) (fun j=>c (i,j)) (k i)=u-(next i).1 := by
    change _ = u-((c₀ i).1+elapsed (e i) (fun j=>c (i,j)) (k i)-t)
    ring
  change firstCut (e i) hδ (hE i) (fun j=>c (i,j)) ((t-(c₀ i).1)+u)=
    k i+firstCut (e i) hδ (hE i) (fun j=>c (i,k i+j))
      ((t-(c₀ i).1)+u-elapsed (e i) (fun j=>c (i,j)) (k i)) at h
  rw [h₂,h₁] at h
  exact h

end MultiplicativeConvolutions.FirstCutComposition
