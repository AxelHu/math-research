import CutOverlaps.PlaceSelectLocateSite
import CutOverlaps.PacketGainTuneDyadic

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}


variable {X : Type*} [Fintype X] [Nonempty X] {p u w : ℕ}

theorem pay (le : k+l ≤ m) : (2:ℝ)^k * period m ≤ period l := by
  rw [period,tolerance_cost]
  exact tolerance_anti (by
    rw [le_sub_iff_add_le', ←Nat.cast_add]
    exact Nat.cast_le.mpr le)

theorem multiply (k : ℕ) : (2:ℝ)^k*period k = 1 := by
  rw [period,tolerance_cost,sub_self,tolerance,neg_zero,Real.rpow_zero]

theorem crossing (card : (Fintype.card X:ℝ) ≤ (2:ℝ)^p) (room : p+e+4 ≤ j) :
    period (2*j) < period e * mesh X j := by
  have h := Localization.crossing (T := (e:ℝ)) (j := j) (l := 2*j)
    (by rw [Real.rpow_natCast]; exact card : (Fintype.card X:ℝ) ≤ (2:ℝ)^(p:ℝ))
    (by exact_mod_cast (show 3+p+e+j < 2*j by omega))
  apply (mul_lt_mul_iff_right₀ (show (0:ℝ)<2^(2*j) by positivity)).mp
  rw [multiply]
  exact lt_trans (by norm_num) h

theorem rates {c : Atlas I V} (small : period v ≤ period c.J/2)
    (card : (Fintype.card X:ℝ) ≤ (2:ℝ)^p) (order : u ≤ j) (stop : p+e+4 ≤ j)
    (fit : c.K*(u+p+1)*(5+v) ≤ j) :
    Rates c v j (u+p+1) (2*j) (period e*mesh X j) (period (u+p+1)) :=
  ⟨small,by omega,by omega,le_rfl,crossing card stop,fit⟩

def error (w m : ℕ) := (2:ℝ)^(m+2)*period w

theorem error_pos (w m : ℕ) : 0 < error w m :=
  mul_pos (by positivity) (period_pos _)

omit [Nonempty X] in
theorem price {N : ℕ} (pc : 0 ≤ C)
    (card : (Fintype.card X:ℝ) ≤ (2:ℝ)^p) (cap : C ≤ (2:ℝ)^b)
    (room : p+b+m+3+e+j+N ≤ w) :
    (2*Fintype.card X)*C*error w m ≤ period e*period j*period N := by
  calc
    _ ≤ 2*(2:ℝ)^p*2^b*error w m := by
      have := error_pos w m
      gcongr
    _ = (2:ℝ)^(p+b+m+3)*period w := by
      rw [error,pow_add,pow_add,pow_add,pow_add]
      ring
    _ ≤ _ := by
      rw [←Probe.period_sum,←Probe.period_sum]
      exact pay (by omega)

theorem narrow {lo : ℕ} (le : k ≤ m) (room : m+e+lo ≤ w) :
    (k:ℝ)*period w ≤ period e*period lo := by
  have low : (k:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast le.trans (Nat.lt_two_pow_self).le
  rw [←Probe.period_sum]
  exact (mul_le_mul_of_nonneg_right low (period_pos _).le).trans (pay (by omega))

end Locate

end CutOverlaps.History.Sets
