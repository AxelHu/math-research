import MultiplicativeConvolutions.ActualBoundedFinalStates
import MultiplicativeConvolutions.OriginalEntropyUniformLower
/-! The precise true root clock state, not merely some diagonal with the right norm bounds, is admissible for the entropy concentration theorem. -/
noncomputable section
namespace MultiplicativeConvolutions.RootAdmissibleState
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualBoundedFinalStates MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.CompactClockStateSpace MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.OriginalEntropyUniformLower
variable {I : Type*} [Fintype I] {m : I→ℕ} (s : ∀ i,Fin (m i)→ℝ)
theorem root_state (hs : ∀ i j,0<abs (s i j)) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (z : ∀ i,Fin (m i)) (hz : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (z i))
    (x : Path m) {t : ℝ} (ht : 0≤t) :
    ∃ v : admissible s z, embedState v.val.val=advance s ha hA t (origin I) x := by
  have ho : embedState ((0:clockGroup s).val)=origin I := by
    funext i;change ((0:ℝ),signValue 0*Real.exp (-(0:ℝ)))=(0,1);simp [signValue]
  have hz₀ : (0:clockGroup s)∈admissible s z:=by
    apply subset_closure
    intro i
    exact ⟨le_rfl,ha.trans_le (hA i (z i))⟩
  exact ⟨⟨groupAdvance s ha hA t 0 x,groupAdvance_preserves_stateSpace s hs ha hA _ hz 0 hz₀ x ht⟩,
    (embed_groupAdvance s hs ha hA t 0 x).trans (by rw [ho])⟩
end MultiplicativeConvolutions.RootAdmissibleState
