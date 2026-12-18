import MultiplicativeConvolutions.QuantitativeJumpBit
import MultiplicativeConvolutions.WeightedJumpChannel

/-! Identify the actual clipped coarse/fine channels in the protected
shifted window with one deterministic map from the fine labels.
The weighted gain then bounds the mass of actual jumps at a fixed
state and calendar. -/
noncomputable section
namespace MultiplicativeConvolutions.JumpChannelOriginalGrids
open MeasureTheory Filter Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FairBitCoarsenedInformation
open MultiplicativeConvolutions.FairBitNesting
open MultiplicativeConvolutions.GeneralIntegerShiftCoarsening
open MultiplicativeConvolutions.FineDisplacementDetection
open MultiplicativeConvolutions.DisplacementForcesEntropy
open MultiplicativeConvolutions.QuantitativeJumpBit
open MultiplicativeConvolutions.WeightedJumpChannel
open MultiplicativeConvolutions.CoarseShiftInformation
open scoped Classical BigOperators ENNReal

universe u
variable {J : Type*} [Fintype J]

def windowMultiplier (q : ℕ) : ℕ := q^3+2*q

omit [Fintype J] in
theorem original_window_fine_coarse {q : ℕ} (hq : 0<q) (i : Fin q) (r s : ℕ)
    (a x : J→ℝ)
    (hF : ∀ j,-(r:ℝ)≤((q:ℝ)^2+1)*(x j+a j)+(i.val:ℝ)/q ∧
      ((q:ℝ)^2+1)*(x j+a j)+(i.val:ℝ)/q≤r) :
    alignedGridCoarsen q (windowMultiplier q) s r i (fineBitObservations q r a i x)=
      coarseBitObservations q s a i x := by
  let y (j : J) := (x j+a j)/((q:ℝ)^2+1)
  have hPos : 0<(q:ℝ)^2+1 := by positivity
  have hEq (j : J) : ((q:ℝ)*(windowMultiplier q:ℝ)+1)*y j+(i.val:ℝ)/q =
      ((q:ℝ)^2+1)*(x j+a j)+(i.val:ℝ)/q := by
    unfold y windowMultiplier
    push_cast
    field_simp
    ring
  have hBound (j : J) : -(r:ℝ)≤((q:ℝ)*(windowMultiplier q:ℝ)+1)*y j+(i.val:ℝ)/q ∧
      ((q:ℝ)*(windowMultiplier q:ℝ)+1)*y j+(i.val:ℝ)/q≤r := by rw [hEq]; exact hF j
  have h := integer_aligned_grid_coarsening hq (windowMultiplier q) i s r y hBound
  simp_rw [hEq] at h
  exact h

set_option maxHeartbeats 1700000 in
theorem actual_jump_channel_bound (δ : ℝ) (hδ : 0<δ) :
    ∃ κ : ℝ,0<κ ∧ ∀ (W : Type u) [Fintype W] (μ : Measure (J→ℝ)) [IsProbabilityMeasure μ]
      (q r s : ℕ) (_hq : 0<q) (a : W→J→ℝ) (p : W→ℝ) (P : W→W→ℝ)
      ( _hP : ∀ u v,0≤P u v) ( _h₁ : ∀ u,(∑ v,P u v)=p u) ( _h₂ : ∀ v,(∑ u,P u v)=p v)
      (L : Finset (W×W)),
      (((q:ℝ)^2+1)⁻¹≤δ) →
      (Fintype.card J:ℝ)*Real.log 2≤(q:ℝ)*κ/2 →
      (∀ i : Fin q,∀ w,∀ᵐ x ∂μ,∀ j,-(r:ℝ)≤((q:ℝ)^2+1)*(x j+a w j)+(i.val:ℝ)/q ∧
         ((q:ℝ)^2+1)*(x j+a w j)+(i.val:ℝ)/q≤r) →
      (∀ uv∈L, ∀ j,|a uv.1 j-a uv.2 j|/((q:ℝ)^2+1)<1/(q:ℝ)) →
      (∀ uv∈L, ¬∃ π : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure π ∧ π.map Prod.fst=μ ∧
         π.map Prod.snd=μ ∧ π.real (badDisplacement (a uv.1-a uv.2) δ)≤δ) →
      (∑ uv∈L,P uv.1 uv.2)*((q:ℝ)*κ/2)≤
        ∑ i : Fin q, (channelInformation p (fun w=>obsWeight μ (fineBitObservations q r (a w) i))-
          channelInformation p (fun w=>obsWeight μ (coarseBitObservations q s (a w) i))) := by
  obtain ⟨κ,hκ,hDetect⟩ := quantitative_jump_bit (J:=J) δ hδ
  refine ⟨κ,hκ,?_⟩
  intro W _ μ hμ q r s hq a p P hP h₁ h₂ L hδq hB hF hNear hNo
  letI := hμ
  let K (i : Fin q) (w : W) := obsWeight μ (fineBitObservations q r (a w) i)
  let c (i : Fin q) := alignedGridCoarsen (J:=J) q (windowMultiplier q) s r i
  have hLaw (i : Fin q) (w : W) : obsWeight μ (coarseBitObservations q s (a w) i)=pushWeight (K i w) (c i) := by
    apply obsWeight_map_coarse μ _ (measurable_shiftedFineLabel r _ _ _) _ (c i)
    filter_upwards [hF i w] with x hx
    exact (original_window_fine_coarse hq i r s (a w) x hx).symm
  have h1 (uv : W×W) (h : uv∈L) : (q:ℝ)*κ/2≤jumpChannelGain K c uv := by
    have h' := hDetect μ q r s hq (a uv.1) (a uv.2) hδq (hNear uv h)
      (fun i=>hF i uv.1) (fun i=>hF i uv.2) (hNo uv h) hB
    unfold jumpBitSum at h'
    simp only [hLaw] at h'
    exact h'
  simpa only [K,←hLaw] using weighted_jump_channel_bound p P hP h₁ h₂ K
    (fun _ _ _=>ENNReal.toReal_nonneg)
    (fun i w=>obsWeight_sum μ _ (measurable_shiftedFineLabel r _ (a w) _)) c L ((q:ℝ)*κ/2) h1

end MultiplicativeConvolutions.JumpChannelOriginalGrids
