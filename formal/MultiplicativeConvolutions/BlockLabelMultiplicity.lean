import MultiplicativeConvolutions.BlockedSpareResampling
import MultiplicativeConvolutions.FiniteClockStateCounts

/-! The distinct signed slopes and activation flags of the actual
h-blocks have polynomial, not exponential, cardinality. Only their
values (not their count-vector encodings) are revealed. -/
noncomputable section
namespace MultiplicativeConvolutions.BlockLabelMultiplicity
open Set Finset MeasureTheory
open scoped Classical BigOperators
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.FiniteClockStateCounts
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.ActualClockRescaling
variable {m h : ℕ} [NeZero m]

def rawLabel (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) (j : BlockCode m h) : ℝ×Bool :=
  (encodedSlope s j,decide (j∈encodedActive u v hh))

def labels (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) := Finset.univ.image (rawLabel s u v hh)
abbrev Letter (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) := ↥(labels s u v hh)
def observed (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) (j : BlockCode m h) : Letter s u v hh :=
  ⟨rawLabel s u v hh j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

theorem card_labels (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) :
    Fintype.card (Letter s u v hh)≤2*(h+1)^m := by
  let f (t : (Fin m→Fin (h+1))×Bool) : ℝ×Bool := (∏ i,s i^(t.1 i).val,t.2)
  have hi : labels s u v hh ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    let w := extendBlock (decode j)
    let q (i : Fin m) : Fin (h+1) := ⟨counts w h i,Nat.lt_succ_of_le (counts_le w h i)⟩
    refine Finset.mem_image.mpr ⟨⟨q,(rawLabel s u v hh j).2⟩,Finset.mem_univ _,?_⟩
    apply Prod.ext
    · exact (slope_by_counts s w h).symm
    · rfl
  calc
    _ = (labels s u v hh).card := Fintype.card_coe _
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hi
    _ ≤ (Finset.univ : Finset ((Fin m→Fin (h+1))×Bool)).card := Finset.card_image_le
    _ = _ := by simp [Nat.mul_comm]
end MultiplicativeConvolutions.BlockLabelMultiplicity
