import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! Meromorphic versus regular divisors. I may be any finite set of
places containing their supports. There is no denominator hypothesis
on the initial infinitesimal displacement J. -/
namespace QuinticCoefficient
variable {I : Type*} [Fintype I]

theorem zeros (J E : I → ℤ) (reg : ∀ i, 0 ≤ E i)
    (van : ∀ i, 0 < J i → 2*J i ≤ E i) :
    2*(∑ i, J i) ≤ ∑ i, E i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0 < J i
  · exact van i h
  · have e := reg i
    omega

theorem rank_one {m d H : ℤ} (J E : I → ℤ)
    (num : m+4*d < 2*H)
    (degreeJ : ∑ i, J i = 2*H-4*d)
    (degreeE : ∑ i, E i = 2*m)
    (reg : ∀ i, 0 ≤ E i)
    (van : ∀ i, 0 < J i → 2*J i ≤ E i) : False := by
  have := zeros J E reg van
  omega

theorem total {H d y g a D c : ℤ} (n J k κ : I → ℤ)
    (hd : H = 5*d-4*y-g)
    (cs : c = 2*d-4*y-2*a-∑ i, k i)
    (hj : ∑ i, J i = 2*H-4*d-2*a)
    (hκ : ∑ i, κ i = D)
    (hn : ∀ i, n i = J i-2*k i-κ i) :
    ∑ i, n i = 2*(c+d-g+a)-D := by
  simp only [hn, Finset.sum_sub_distrib, ← Finset.mul_sum, hj, hκ]
  omega

theorem full {H m d D y g a c : ℤ} (n C B : I → ℤ)
    (ha : 0 < a) (hd : H = 5*d-4*y-g)
    (hm : m = 4*d+D)
    (orders : ∀ i, 2*n i-C i ≤ B i)
    (sn : ∑ i, n i = 2*(c+d-g+a)-D)
    (sc : ∑ i, C i = 4*c)
    (sb : ∑ i, B i = H-4*d+16*y) :
    D+3*(H-m)+4*a ≤ 0 ∧ D+3*(H-m)<0 := by
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => orders i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sn, sc, sb] at z
  omega

theorem missing {H m d D y g a c : ℤ} (n f C Y b : I → ℤ)
    (ha : 0 < a) (hd : H = 5*d-4*y-g)
    (hm : m = 4*d+D)
    (orders : ∀ i, n i+f i-C i ≤ 4*Y i+b i)
    (sn : ∑ i, n i = 2*(c+d-g+a)-D)
    (sf : ∑ i, f i = g)
    (sc : ∑ i, C i = 3*c)
    (sy : ∑ i, Y i = y)
    (sb : ∑ i, b i = d-c) :
    H-m+2*a ≤ 0 ∧ H+1<m := by
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => orders i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, sn, sf, sc, sy, sb] at z
  omega

theorem comparison (h H m m₀ : ℤ) (nonneg : 0 ≤ m₀) (loss : m₀ ≤ m) (wr : 2*h ≤ 3*m)
    (step : h < 2*H → m+m₀ < 2*H → m ≤ H+1 →
      m-m₀+3*(H-m) < 0 ∨ H+1 < m) :
    H ≤ m ∧ (m=H → m₀=m) ∧ (m=H+1 → 4 ≤ H → H-1 ≤ m₀) := by
  by_cases hH : h < 2*H
  · by_cases hm : m+m₀ < 2*H
    · by_cases h₁ : m ≤ H+1
      · have := step hH hm h₁
        omega
      · omega
    · omega
  · omega

end QuinticCoefficient
