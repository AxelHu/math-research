import MultiplicativeConvolutions.CanonicalBlockModel
import MultiplicativeConvolutions.BlockLabelMultiplicity

/-! Before the fixed prefix cut the true and canonical affine centers
differ by an explicit displacement determined by the signed block
slopes and one bit per block. No probabilistic independence of that
bit and the input is assumed in this equality. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCanonicalPrefixOffset
open Set MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedFrontExchange
open MultiplicativeConvolutions.SpareInvolutionLaw
variable {E : Set ℝ} {m h : ℕ} [NeZero m]

theorem original_intercept (S : CodingData E m) (b s : Fin m→ℝ) (hS : ∀ i z,(S.S i).map z=b i+s i*z)
    {u v : Fin m} (huv : u≠v) (hh : 1<h) (j : BlockCode m h) :
    encodedShift S j=encodedShift S (pick u v hh j)+(if encodedSide u v hh j then pairGap b s u v else 0) := by
  have H := encodedFront_shift_gap S b s hS huv hh j
  by_cases ht : encodedSide u v hh j=true
  · have hz : j∈encodedActive u v hh := by
      right
      exact of_decide_eq_true ht
    simpa only [pick,orientedAltern,if_pos ht,if_pos hz,pairGap] using H
  · simp [pick,orientedCanon,ht]

def offset (Δ : ℝ) : ℕ→(ℕ→ℝ×Bool)→ℝ
  | 0,_ => 0
  | n+1,w => (if (w 0).2 then Δ else 0)+(w 0).1*offset Δ n (fun i=>w (i+1))

theorem offset_prefix_congr (Δ : ℝ) (N : ℕ) (w w' : ℕ→ℝ×Bool) (h : ∀ i<N,w i=w' i) :
    offset Δ N w=offset Δ N w' := by
  induction N generalizing w w' with
  | zero => rfl
  | succ n ih =>
    simp only [offset,h 0 (Nat.zero_lt_succ _)]
    rw [ih (fun i=>w (i+1)) (fun i=>w' (i+1)) (fun i hi=>h (i+1) (by omega))]

theorem prefix_offset (S : CodingData E m) (b s : Fin m→ℝ) (hS : ∀ i z,(S.S i).map z=b i+s i*z)
    {u v : Fin m} (huv : u≠v) (hh : 1<h) (N : ℕ) (w : ℕ→BlockCode m h) (z : ℝ) :
    wordMap (blockedCoding S (zero_lt_one.trans hh)).S N w z=
      wordMap (canonicalCoding S u v hh).S N w z+
        offset (pairGap b s u v) N (fun i=>(encodedSlope s (w i),encodedSide u v hh (w i))) := by
  induction N generalizing w with
  | zero => simp [wordMap,offset]
  | succ n ih =>
    rw [wordMap,wordMap,canonical_affine S b s hS u v hh]
    have hr := blocked_map_affine S b s hS (zero_lt_one.trans hh) (w 0)
      (wordMap (blockedCoding S (zero_lt_one.trans hh)).S n (tail w) z)
    change _=encodedShift S (w 0)+encodedSlope s (w 0)*_ at hr
    rw [hr,original_intercept S b s hS huv hh,ih (tail w)]
    simp only [offset,tail]
    ring
end MultiplicativeConvolutions.OriginalCanonicalPrefixOffset
