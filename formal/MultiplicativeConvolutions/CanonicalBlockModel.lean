import MultiplicativeConvolutions.RelabelOriginalCoding
import MultiplicativeConvolutions.BlockedSpareResampling

/-! The canonicalized translations define a genuine coding model on the
original compact invariant set, with exactly the original signed block
contractions and the true canonical series (not an auxiliary kernel). -/
noncomputable section
namespace MultiplicativeConvolutions.CanonicalBlockModel
open Set MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.RelabelOriginalCoding
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.SpareInvolutionLaw
variable {E : Set ℝ} {m h : ℕ} [NeZero m]

def pick (u v : Fin m) (hh : 1<h) : BlockCode m h→BlockCode m h :=
  orientedCanon (encodedFront u v hh) (encodedSide u v hh)

def canonicalCoding (S : CodingData E m) (u v : Fin m) (hh : 1<h) :=
  relabel (blockedCoding S (zero_lt_one.trans hh)) (pick u v hh)

theorem canonical_code (S : CodingData E m) (u v : Fin m) (hh : 1<h) (w : ℕ→BlockCode m h) :
    (canonicalCoding S u v hh).code w=blockCanonical S u v hh w :=
  relabel_code _ _ w

theorem same_slope (s : Fin m→ℝ) (u v : Fin m) (hh : 1<h) (j : BlockCode m h) :
    encodedSlope s (pick u v hh j)=encodedSlope s j := by
  unfold pick orientedCanon
  split
  · exact encodedFront_preserves_slope s u v hh j
  · rfl

theorem canonical_affine (S : CodingData E m) (b s : Fin m→ℝ) (hS : ∀ i z,(S.S i).map z=b i+s i*z)
    (u v : Fin m) (hh : 1<h) (j : BlockCode m h) (z : ℝ) :
    ((canonicalCoding S u v hh).S j).map z=encodedShift S (pick u v hh j)+encodedSlope s j*z := by
  have ht := blocked_map_affine S b s hS (zero_lt_one.trans hh) (pick u v hh j) z
  change _=encodedShift S (pick u v hh j)+encodedSlope s (pick u v hh j)*z at ht
  rw [same_slope] at ht
  exact ht
end MultiplicativeConvolutions.CanonicalBlockModel
