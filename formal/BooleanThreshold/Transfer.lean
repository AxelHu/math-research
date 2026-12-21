import BooleanThreshold.Threshold
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Threshold transfer for finite weighted samples of varying cardinality.
The scale can tend to zero at an arbitrary speed. -/

noncomputable section
namespace BooleanThreshold

open Finset Filter Topology

structure Sample where
  size : ℕ
  weight : Fin size → ℝ
  value : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  unit : ∀ i, 0 ≤ value i ∧ value i ≤ 1

namespace Sample

def mean (s : Sample) (f : ℝ → ℝ) := ∑ i, s.weight i * f (s.value i)

def mass (s : Sample) (l r : Bool) (b : ℝ) := s.mean (threshold l r b)

def moment (s : Sample) (j : ℕ) := s.mean (kernel j)

theorem threshold_sum (s : Sample) {b : ℝ} {j k : ℕ}
    (hb : 0 < b) (hj : 0 < j) (hk : 0 < k) (hsize : (j:ℝ)*b ≤ 1)
    (i : ℕ) (l r : Bool) :
    s.moment i - (2*(i:ℝ)/j)*s.moment j - 2*s.moment 1 ≤ s.mass l r b ∧
    s.mass l r b ≤ (1+1/((k:ℝ)*b))*s.moment k + 2*s.moment 1 := by
  unfold moment mass mean
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro a _
    have h := threshold_point (s.unit a).1 (s.unit a).2 hb hj hk hsize i l r
    nlinarith only [mul_le_mul_of_nonneg_left h.1 (s.nonneg a)]
  · apply sum_le_sum
    intro a _
    have h := threshold_point (s.unit a).1 (s.unit a).2 hb hj hk hsize i l r
    nlinarith only [mul_le_mul_of_nonneg_left h.2 (s.nonneg a)]

theorem transfer {s : ℕ → Sample} {b v : ℕ → ℝ} {i j k : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ 0 < j n ∧ 0 < k n ∧ (j n:ℝ)*b n ≤ 1 ∧ 0 < v n)
    (hij : Tendsto (fun n => 2*(i n:ℝ)/j n) atTop (𝓝 0))
    (hkb : Tendsto (fun n => 1/((k n:ℝ)*b n)) atTop (𝓝 0))
    (hi : Tendsto (fun n => (s n).moment (i n) / v n) atTop (𝓝 1))
    (hj : Tendsto (fun n => (s n).moment (j n) / v n) atTop (𝓝 1))
    (hk : Tendsto (fun n => (s n).moment (k n) / v n) atTop (𝓝 1))
    (h₁ : Tendsto (fun n => (s n).moment 1 / v n) atTop (𝓝 0))
    (l r : ℕ → Bool) : Tendsto (fun n => (s n).mass (l n) (r n) (b n) / v n) atTop (𝓝 1) := by
  have hl := (hi.sub (hij.mul hj)).sub (h₁.const_mul 2)
  have hu := (((tendsto_const_nhds (x := (1:ℝ))).add hkb).mul hk).add (h₁.const_mul 2)
  simp only [zero_mul,sub_zero,mul_zero,one_mul,add_zero] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hb] with n hn
    obtain ⟨hb',hj',hk',hsize,hv⟩ := hn
    have h := ((s n).threshold_sum hb' hj' hk' hsize (i n) (l n) (r n)).1
    have he := div_le_div_of_nonneg_right h hv.le
    simpa only [sub_div,mul_div_assoc] using he
  · filter_upwards [hb] with n hn
    obtain ⟨hb',hj',hk',hsize,hv⟩ := hn
    have h := ((s n).threshold_sum hb' hj' hk' hsize (i n) (l n) (r n)).2
    have he := div_le_div_of_nonneg_right h hv.le
    simp only [add_div,mul_div_assoc] at he
    exact he

end Sample
end BooleanThreshold
