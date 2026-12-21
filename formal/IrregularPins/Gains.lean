import IrregularPins.TwoCosts

/-! The two finite stopping-depth inequalities cannot both survive the prescribed gain. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


/-- The units of D,U,N,r and all error terms are nats. The zoom exponent β,
the slab fraction c and the weights are dimensionless. -/
def shortfall (p s t q w : ℝ) := p+1-s-w*t-(1-w)*q/2
def lowGain (q w ζ : ℝ) := (1-w)*q/4-ζ
def highGain (w β c : ℝ) := (1-w)*β*c
def gain (q w ζ β c : ℝ) := min (lowGain q w ζ) (highGain w β c)

structure Stops (N D U q w c β F : ℝ) : Prop where
  scale : 0 < N
  floor : 0 ≤ F
  dim : 0 ≤ q
  weight : 0 ≤ w
  left : w ≤ 1
  zoom : 0 ≤ β
  half : N/2-F ≤ D
  late : 3*N/4-F ≤ U

/-- Output of the two weighted Hessian-tree sums, expressed before
dividing by the scale. -/
structure PairBounds (p s t w N E Hd Hu Vd : ℝ) : Prop where
  early : (s-1)*N + w*(t*N) + (1-w)*Hd ≤ p*N+E
  late : (s-1)*N + w*(t*N) + (1-w)*Hu ≤ p*N+E+Vd

def allowance (p s t q w N E F A K H C : ℝ) :=
  shortfall p s t q w*N + E + 2*(q*F+A+K+H)+C

variable {p s t w N D U q c β F A K H C E ζ Hd Hu Vd r : ℝ}

theorem low_bill (S : Stops N D U q w c β F) (B : PairBounds p s t w N E Hd Hu Vd)
    (hb : 0 ≤ A+K+H)
    (hu : q*U - A - K - H ≤ Hu) (hv : Vd ≤ q*D+ζ*N+C-(q*D-A)+K+H) :
    gain q w ζ β c * N ≤ allowance p s t q w N E F A K H C := by
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) S.scale.le)
  have h₀ : 0 ≤ q*F+A+K+H := by linarith only [mul_nonneg S.dim S.floor,hb]
  have ht : 3*q*N/4 - (q*F+A+K+H) ≤ Hu := by
    linarith only [hu,mul_le_mul_of_nonneg_left S.late S.dim]
  unfold lowGain allowance shortfall
  linarith only [B.late,hv,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr S.left),
    mul_nonneg S.weight h₀,mul_nonneg S.dim S.floor]

theorem high_bill (S : Stops N D U q w c β F) (B : PairBounds p s t w N E Hd Hu Vd)
    (ha : 0 ≤ A) (hb : 0 ≤ K+H) (hc : 0 ≤ C)
    (hr : c*N ≤ D-r)
    (hd : q*r-A+(q+β)*(D-r)-2*(K+H)-C ≤ Hd) :
    gain q w ζ β c * N ≤ allowance p s t q w N E F A K H C := by
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) S.scale.le)
  have h₀ : 0 ≤ q*F+A+2*(K+H)+C := by linarith only [mul_nonneg S.dim S.floor,ha,hb,hc]
  have ht : q*N/2+β*c*N-(q*F+A+2*(K+H)+C) ≤ Hd := by
    linarith only [hd,mul_le_mul_of_nonneg_left S.half S.dim,mul_le_mul_of_nonneg_left hr S.zoom]
  unfold highGain allowance shortfall
  linarith only [B.early,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr S.left),
    mul_nonneg S.weight h₀,mul_nonneg S.dim S.floor,ha]

end IrregularPins
