import Mathlib.Algebra.Order.Ring.Int

/-! Signed order arithmetic at one place. All orders in inequalities
are finite. Identically vanishing inputs not used as finite leading
terms can be given arbitrarily large orders. -/
namespace QuinticCoefficient

theorem initial (n h k κ f e G V : ℤ)
    (hk : 0 ≤ 2*k+κ) (hκ : 0 ≤ κ) (hn : n=h-2*k-κ)
    (he : e=f+h-k)
    (l : 4*e ≤ 2*κ+2*h+min (8*G) (2*V)) :
    n+f ≤ e ∧ n+2*f ≤ 4*G ∧ n+2*f ≤ V := by omega

theorem paired (n f v w : ℤ) (hf : 0 ≤ f)
    (hmin : min v w = f) (hmax : n ≤ 2*f)
    (hv : n+2*f ≤ v+w) : n+f ≤ max v w ∧ n+f ≤ 4*f := by omega

theorem single (n s x z b M : ℤ)
    (hn : 0 < n) (hs : 0 < s)
    (hx : min (4*s) n ≤ 4*x) (hz : min (4*s) n ≤ 4*z)
    (hm : min (8*s) (min (3*x) (3*z)) ≤ M)
    (hb : min n (2*M) ≤ b)
    (det : n ≤ 4*s ∨ b ≤ s) :
    n ≤ 4*s ∧ n ≤ b ∧ n ≤ min (16*s) b := by omega

/-- Inequalities from the low branch of the double flag. -/
theorem low (n s t v f H : ℤ)
    (hs : 0 < s) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (hn : 0 < n) (nt : min (s+v) H ≤ t)
    (h₁ : n+f ≤ H) (h₂ : H ≤ 6*s+v+f) :
    n ≤ 16*t ∧ n-min (16*s) n ≤ 4*t := by omega

theorem high_precision (s v f H n : ℤ)
    (hs : 0 < s) (hf : 0 ≤ f)
    (hh : 6*s+v+f < H) (hg : n+2*f ≤ 4*(6*s+v+f)) :
    16*s+6*v+4*f < 6*H ∧ 8*s+3*v+f < 3*H ∧
    n ≤ 24*s+4*v+2*f := by omega

/-- The β coefficient suffices for the total deficit even at the two
different thresholds. The C₁,C₂ orders are lower bounds after transfer. -/
theorem high_full (s v f n B C₁ C₂ : ℤ) (hn : 0 < n)
    (hs : 0 < s) (hv : 0 ≤ v) (hf : 0 ≤ f)
    (cap : n ≤ 24*s+4*v+2*f)
    (beta : min (16*s+6*v) n ≤ B)
    (u : min (16*s+2*f) n ≤ C₁)
    (w : min (16*s+2*f+6*v) n ≤ C₂) :
    2*n-C₁-C₂ ≤ B := by
  by_cases h : 16*s+2*f+6*v ≤ n
  · rw [min_eq_left h] at w
    omega
  · rw [min_eq_right (le_of_not_ge h)] at w
    omega

/-- Unit x: the vanishing entry forces n below the common threshold;
the two estimates give the order of the partner from P₁+P₂. -/
theorem high_paired (n s f B : ℤ)
    (hf : 0 ≤ f) (h : n ≤ 16*s+2*f)
    (beta : min (16*s) n ≤ B) :
    n+f ≤ min (16*(s+f)) (B+4*f) := by omega

/-- Nonunit x and missing second entry. The v term is essential
here and comes from the base order b of the second contraction. -/
theorem high_missing (s v n b C₁ : ℤ)
    (hs : 0 < s) (hv : 0 < v)
    (cap : n ≤ 24*s+4*v) (le : n ≤ 16*s+6*v)
    (cut : v ≤ b) (u : min (16*s) n ≤ C₁) :
    n-C₁ ≤ 4*(s+v)+b := by omega

end QuinticCoefficient
