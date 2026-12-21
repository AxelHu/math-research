import PairedEntropy.Upper
import PairedEntropy.Lower

/-! Explicit deterministic side, error mass and change-of-measure costs in the two-tree estimate. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K] {J l m : ℕ}
  (T : Tilt Ω I J) (A : Plan l m J) (Y : ℕ → ℕ → Ω → K)

variable {d b ε p C B X Z r t eX eY eW : ℝ}

def upperFree (l m J : ℕ) (C d b : ℝ) :=
  (↑(l*m:ℕ):ℝ)*(2*log 2 + C) + d*J*exp (-b)

def lowerFree (l m J : ℕ) (X Z r t d b : ℝ) :=
  X-r - ((J:ℝ)-↑(l*m:ℕ))*(d*b) + l*(Z-t)

def defect (l m J : ℕ) (X Z r t C d b : ℝ) :=
  lowerFree l m J X Z r t d b - upperFree l m J C d b

def errors (l J : ℕ) (X Z eX eY eW p d b : ℝ) :=
  X*eX + l*(Z*eY) + 2*(d*b)*J*(eW/(p/2))

def price (l : ℕ) (d b ε : ℝ) :=
  max (1+(l:ℝ)+d) (3*(d*b)/log (1+ε))

theorem price_pos (l : ℕ) (b ε : ℝ) (hd : 0 ≤ d) : 0 < price l d b ε :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem paired_upper (h : 0 < T.delta) (noise : Ω → Prop)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ C) (hp : 0 < p)
    (hh : exp (d*b)*p ≤ exp (-(2*b))) (hB : 0 < B) (hA : ∀ x, T.A J x ≤ B)
    (hw : T.μ.mass noise ≤ eW) (hf : Fanout T.cell J (exp (d*b))) (hy : Angular Y l m (d*b))
    (hr : Polar T A Y h noise ε p C) :
    HX A (T.law h) T.cell + HY (T.law h) Y l m ≤
      upperFree l m J C d b + d*(T.law h).kl T.μ +
      3*(d*b)*(∑ i ∈ range J, (T.law h).mass (T.unstable ε i)) +
      (B/T.delta)*(2*(d*b)*J*(eW/(p/2))) := by
  have ht := polar_sum T A Y h noise (mul_nonneg hd hb) hc hf hy hr
  have hl := light_spatial _ _ T.cell (T.ac h) T.nested hf hp.le hh hd hb
  have hu := wrong_charge T h noise hp hB hA hw
  unfold upperFree
  linarith only [ht,hl,mul_le_mul_of_nonneg_left hu (mul_nonneg hd hb)]

variable {F G : Type*} [Fintype F] [Fintype G]

theorem paired_lower (h : 0 < T.delta) (source : Ω → F) (angle : ℕ → Ω → G)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hB : 0 < B) (hA : ∀ x, T.A J x ≤ B)
    (hf : Fanout T.cell J (exp (d*b))) (hy : Angular Y l m (d*b))
    (hx : Terminal T.μ T.E source T.cell J r X eX)
    (ha : ∀ i < l, Terminal T.μ T.E (angle i) (Y i) m t Z eY) :
    lowerFree l m J X Z r t d b - (1+(l:ℝ))*(T.law h).kl T.μ -
      (B/T.delta)*(X*eX+l*(Z*eY)) ≤ HX A (T.law h) T.cell + HY (T.law h) Y l m := by
  have h₁ := spatial_lower T A h source hB hA (mul_nonneg hd hb) hf hx
  have h₂ := angular_lower T Y h angle hB hA hy ha
  unfold lowerFree
  linarith only [h₁,h₂]

end PairedEntropy
