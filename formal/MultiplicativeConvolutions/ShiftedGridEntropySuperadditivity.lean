import MultiplicativeConvolutions.ActualObservationChain
import MultiplicativeConvolutions.ShiftedGridCoarseLists

/-! Turn the exact observation-level entropy inequality into a uniform grid
bound. All coarse/fine grid and prefix-center ambiguity counts are derived
from the actual floor labels, including arbitrary shifts/non-nesting. -/
noncomputable section
namespace MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity

open Filter MeasureTheory Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.CalendarGridList
open scoped Classical BigOperators
variable {X I W : Type*} [MeasurableSpace X] [Fintype I] [MeasurableSpace W]
  [MeasurableSingletonClass W] [Fintype W]

def integerWord {K : ℕ} (w : GridWord I K) : I→ℤ := fun i=>(w i).val

omit [Fintype I] in
theorem integerWord_inj (K : ℕ) : Function.Injective (integerWord : GridWord I K→I→ℤ) := by
  intro x y h
  exact funext fun i=>Subtype.ext (congrFun h i)

def pullList (K : ℕ) (s : Finset (I→ℤ)) : Finset (GridWord I K) :=
  Finset.univ.filter fun w=>integerWord w ∈ s

theorem pullList_mem {K : ℕ} {s : Finset (I→ℤ)} {w : GridWord I K} :
    w∈pullList K s ↔ integerWord w∈s := by simp [pullList]

theorem pullList_card (K : ℕ) (s : Finset (I→ℤ)) : (pullList K s).card≤s.card :=
  Finset.card_le_card_of_injOn integerWord (fun _ h=>pullList_mem.mp h)
    (integerWord_inj K).injOn

omit [Fintype I] in
theorem grid_to_integers (K : ℕ) (r : ℝ) (u y : I→ℝ)
    (h : ∀ i,-(K:ℝ)≤r*y i+u i ∧ r*y i+u i≤(K:ℝ)) :
    integerWord (floorWord K (fun i=>r*y i+u i))=shiftedIndex r u y :=
  funext fun i=>clipped_grid_matches K _ h i

theorem shifted_grid_prefix_superadditivity (Q : Measure X) [IsProbabilityMeasure Q]
    (F : X→I→ℝ) (hF : Measurable F) (w : X→W) (hw : Measurable w)
    {q R : ℝ} (hq : 0≤q) (hR : 0<R) (hqR : q≤R)
    (u v : I→ℝ) (D K L : ℕ) (center : W→I→ℝ)
    (hcenter : ∀ᵐ x ∂Q,∀ i,|q*F x i-q*center (w x) i|≤D)
    (hK : ∀ᵐ x ∂Q,∀ i,-(K:ℝ)≤q*F x i+u i ∧ q*F x i+u i≤(K:ℝ))
    (hL : ∀ᵐ x ∂Q,∀ i,-(L:ℝ)≤R*F x i+v i ∧ R*F x i+v i≤(L:ℝ)) :
    let f := fun x=>floorWord K (fun i=>q*F x i+u i)
    let g := fun x=>floorWord L (fun i=>R*F x i+v i)
    obsEntropy Q g≥obsEntropy Q f+
      (∑ a,obsWeight Q w a*obsEntropy (fiberLaw Q w a) g)
      -Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ)-Real.log (5^(Fintype.card I):ℕ) := by
  intro f g
  let S a := pullList K (candidates (D+1) (shiftedIndex q u (center a)))
  obtain ⟨T,hTcard,hTmem⟩ := coarse_list_given_fine_index hq hR hqR u v (Set.range F)
  let T' (a : GridWord I L) := pullList K (T (integerWord a))
  have hf : Measurable f := (measurable_floorWord K).comp <|
    measurable_pi_lambda _ fun i=>(measurable_const.mul ((measurable_pi_apply i).comp hF)).add measurable_const
  have hg : Measurable g := (measurable_floorWord L).comp <|
    measurable_pi_lambda _ fun i=>(measurable_const.mul ((measurable_pi_apply i).comp hF)).add measurable_const
  apply actual_obs_entropy_three_labels_ae Q w f g hw hf hg S T'
  · filter_upwards [hcenter,hK] with x hxD hxK
    apply pullList_mem.mpr
    rw [grid_to_integers K q u (F x) hxK]
    have hD (i : I) :
        |1*(q*F x i+u i)-1*(q*center (w x) i+u i)|≤D := by
      rw [show 1*(q*F x i+u i)-1*(q*center (w x) i+u i)=q*F x i-q*center (w x) i by ring]
      exact hxD i
    have h := gridIndex_mem_candidates 1 (fun i=>q*F x i+u i) (fun i=>q*center (w x) i+u i) D hD
    have he (z : I→ℝ) : gridIndex 1 (fun i=>q*z i+u i)=shiftedIndex q u z := by
      funext i
      simp [gridIndex,shiftedIndex]
    rwa [he (F x),he (center (w x))] at h
  · filter_upwards [hK,hL] with x hxK hxL
    apply pullList_mem.mpr
    rw [grid_to_integers K q u (F x) hxK,grid_to_integers L R v (F x) hxL]
    exact hTmem (F x) ⟨x,rfl⟩
  · intro a
    exact (pullList_card _ _).trans (by rw [candidates_card])
  · exact fun b=>(pullList_card _ _).trans (hTcard (integerWord b))

end MultiplicativeConvolutions.ShiftedGridEntropySuperadditivity
