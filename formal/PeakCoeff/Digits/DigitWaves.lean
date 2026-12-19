import PeakCoeff.Digits.HalfPhase
import PeakCoeff.CantorWaves

/-! Real wave sums from the actual peak set and measured Fourier values.
The spatial variable is in radians. Thus the pressure integral below
uses a full normalized period. -/

noncomputable section
namespace PeakDigits
open Real MeasureTheory PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate Filter Topology Finset

def wave (s : ℕ) (ν : Measure ℝ) (a : ℝ) (m n : ℕ) (x : ℝ) :=
  ∑ᶠ v ∈ representatives s ν a,
    paperPhase ν ((s:ℝ)^n*v)^m * cis ((s:ℝ)^n*v*x)

def waveSum (s : ℕ) (ν : Measure ℝ) (a : ℝ) (m N : ℕ) (x : ℝ) :=
  ∑ n ∈ range N, (wave s ν a m n x).re

def optimum (s : ℕ) (ν : Measure ℝ) (a : ℝ) (m N : ℕ) :=
  sSup (Set.range (waveSum s ν a m N))

def partition (s : ℕ) (ν : Measure ℝ) (a t : ℝ) (m N : ℕ) :=
  ∫ x in (0:ℝ)..1, exp (t*waveSum s ν a m N (2*π*x))

def angularSum (s : ℕ) (ω : ℝ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ range N, 2*cos ((s:ℝ)^n*x+ω)

namespace Law
variable {s : ℕ} {p a : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s p ν)
include H

theorem positive_phase (n : ℕ) :
    paperPhase ν ((s:ℝ)^n) = paperPhase ν 1 := by
  rw [paperPhase,paperPhase,H.at_powers]

theorem wave_pair (ha : 1/(s:ℝ)<a) (ha' : a<1) (m n : ℕ) (x : ℝ) :
    wave s ν a m n x = ((2*(paperPhase ν 1^m * cis ((s:ℝ)^n*x)).re : ℝ):ℂ) := by
  rw [wave,H.two_representatives ha ha',finsum_mem_insert _
    (by simp; norm_num : (1:ℝ) ∉ {(-1:ℝ)}) (Set.finite_singleton _),finsum_mem_singleton]
  simp only [mul_one,mul_neg,neg_mul,paperPhase_neg,H.positive_phase,cis_neg]
  rw [←map_pow,←map_mul,Complex.add_conj]

theorem wave_cosine (ha : 1/(s:ℝ)<a) (ha' : a<1)
    {φ : ℝ} (hp : paperPhase ν 1 = cis φ) (m N : ℕ) :
    waveSum s ν a m N = angularSum s (m*φ) N := by
  funext x
  unfold waveSum angularSum
  apply sum_congr rfl
  intro n _
  rw [H.wave_pair ha ha',hp,cis_pow,←cis_add,cis_re,Complex.ofReal_re,add_comm]

end Law

namespace Law
variable {s : ℕ} {a : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s (1/2) ν)
include H

theorem equal_weights (ha : 1/(s:ℝ)<a) (ha' : a<1) (m N : ℕ) :
    waveSum s ν a m N = angularSum s (-(m*angle s)) N := by
  have he := H.half_paperPhase 0
  rw [pow_zero] at he
  rw [H.wave_cosine ha ha' he,mul_neg]

end Law

namespace Law
variable {a : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law 3 (1/2) ν)
include H

theorem ternary (ha : 1/3<a) (ha' : a<1) (m N : ℕ) :
    waveSum 3 ν a m N = PeakCoeff.ternarySum m N := by
  rw [H.equal_weights (by norm_num; exact ha) ha']
  funext x
  unfold angularSum PeakCoeff.ternarySum angle
  norm_num [sub_eq_add_neg]

theorem cantor (ha : 1/3<a) (ha' : a<1) {t : ℝ} (ht : 0<t) :
    ∃ odd even : ℝ, odd < even ∧ ∀ m : ℕ,
      Tendsto (fun N : ℕ => log (partition 3 ν a t m N) / N)
        atTop (𝓝 (if Even m then even else odd)) ∧
      Tendsto (fun N : ℕ => optimum 3 ν a m N / N)
        atTop (𝓝 (if Even m then 2 else √2)) := by
  simp only [partition,optimum,H.ternary ha ha']
  exact PeakCoeff.cantor_wave_laws ht

end Law
end PeakDigits
