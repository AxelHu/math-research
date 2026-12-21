import CutOverlaps.BookMixture

/-! One profile works for every admissible law on the
subset sums of a fixed list, and for every finite set
of levels. All constants precede the list and its size. -/

noncomputable section
open Finset Filter
namespace CutOverlaps.Dictionary

variable {E I : Type*} [AddCommMonoid E] [Fintype I] {g : Gauge E}
    {B ε : ℝ} {n : ℕ}

namespace Scale
variable (s : Scale g B ε)

def factor := B*s.norm/s.delta

theorem factor_pos : 0 < s.factor :=
  div_pos (mul_pos (zero_lt_one.trans_le s.big) s.norm_pos) s.positive

theorem arithmetic {x t d : ℝ} (low : x ≤ B*n) (tn : 0 ≤ t) (dn : 0 ≤ d)
    (full : ε*n ≤ x → t < s.delta*n → s.delta*n ≤ d*s.norm) :
    x ≤ ε*n + s.factor*(t+d) := by
  by_cases ok : ε*n ≤ x
  · have cap : s.delta*n ≤ (t+d)*s.norm := by
      rcases lt_or_ge t (s.delta*n) with cheap|high
      · exact (full ok cheap).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left tn) s.norm_pos.le)
      exact high.trans ((le_add_of_nonneg_right dn).trans
        (le_mul_of_one_le_right (add_nonneg tn dn) s.norm_one))
    have spend := (div_le_iff₀ s.norm_pos).mpr cap
    refine low.trans (le_add_of_nonneg_of_le (mul_nonneg s.fee.le (Nat.cast_nonneg _)) ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left spend s.factor_pos.le)
    have p := s.positive
    have q := s.norm_pos
    unfold factor
    apply le_of_eq
    field_simp
  exact (le_of_not_ge ok).trans
    (le_add_of_nonneg_right (mul_nonneg s.factor_pos.le (add_nonneg tn dn)))

theorem uniform (v : I → E) (size : (Fintype.card I:ℝ) ≤ B*n)
    (enough : g.C s.m ≤ ε*s.m*n/4) :
    ∃ b : Mask n, ∀ p : Law E, g.valid p → Fits v p → ∀ A : Finset ℤ,
      p.information ≤ ε*n + s.factor*(g.tail p A + ∑ h ∈ A, b.weight h) := by
  obtain ⟨k,short,x,ok,cover⟩ := s.cover (v := v) size enough
  let b := s.mixture size short x ok
  refine ⟨b,?_⟩
  intro p valid fit A
  refine s.arithmetic ((bound v fit).trans size) (g.tail_nn valid A)
    (sum_nonneg fun _ _ => b.nn _) ?_
  intro high cheap
  obtain ⟨i,hi⟩ := cover ⟨p,A⟩ ⟨fit,valid,high,cheap⟩
  exact hi.trans (s.captures size short x ok A i)

end Scale

universe u

theorem universal (g : Gauge E) (big : 1 ≤ B) (fee : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {I : Type u} [Fintype I],
      ∀ v : I → E, (Fintype.card I:ℝ) ≤ B*n →
      ∃ b : Mask n, ∀ p : Law E, g.valid p → Fits v p → ∀ A : Finset ℤ,
        p.information ≤ ε*n + C*(g.tail p A + ∑ h ∈ A, b.weight h) := by
  obtain ⟨s⟩ := Scale.choose g big fee
  refine ⟨s.factor,s.factor_pos,?_⟩
  filter_upwards [s.eventual] with n large
  intro I inst v size
  exact s.uniform v size large

end CutOverlaps.Dictionary
