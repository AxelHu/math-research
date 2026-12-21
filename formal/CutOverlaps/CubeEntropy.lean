import CutOverlaps.CubeReading

/-! Taking the expectation of the pointwise information bound
yields the sum of logarithmic effective side lengths. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells
variable {K E : Type*} [Fintype K] {m M : ℕ} {p : Fin m → Law E}
variable {V : Terms p K} {σ : K → ℝ}

theorem full (p : Fin m → Law E) (x : Samples p) : 0 < atoms p x := by
  rw [atoms,Narrow.atom]
  exact prod_pos fun i _ => (p i).positive (x i)

def span (M : ℕ) (s : ℝ) := Real.log (1+M*s) / Real.log 2

def gain (M : ℕ) (σ : K → ℝ) :=
  ∑ j, span M (σ j) - (Fintype.card K:ℝ) * (Real.log 44 / Real.log 2)

theorem gain_le (hM : 0 < M)
    (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (hσ : ∀ j, 0 ≤ σ j) (h₂ : ∀ j, σ j ≤ 2) (x : Samples p) :
    gain M σ ≤ bits (cubeMass V M (packetSum V x)) := by
  have ht (j : K) : 0 < 1+M*σ j := by have := hσ j; positivity
  have hp : 0 < bins M σ := prod_pos fun j _ => ht j
  have px : 0 < cubeMass V M (packetSum V x) :=
    (full p x).trans_le (measureReal_mono (Set.singleton_subset_iff.mpr rfl))
  have h := Real.log_le_log (mul_pos px hp) (mass_bound hM hc hs hd hσ h₂ (packetSum V x))
  rw [Real.log_mul px.ne' hp.ne',Real.log_pow,bins,
    Real.log_prod (fun j _ => (ht j).ne')] at h
  unfold gain bits span
  rw [←sum_div,←mul_div_assoc,←sub_div]
  exact (div_le_div_iff_of_pos_right log_two_pos).mpr (by linarith)

theorem entropy_lower (hM : 0 < M)
    (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (hσ : ∀ j, 0 ≤ σ j) (h₂ : ∀ j, σ j ≤ 2) :
    gain M σ ≤ price (Narrow.copies p) (fun x => mesh M (packetSum V x)) := by
  rw [price,entropy,setIntegral_univ]
  have h (x : Samples p) : gain M σ ≤ score (Narrow.copies p) Set.univ
      (label (fun y => mesh M (packetSum V y))) (blank _) x := by
    simp only [score,pointCost,pair_unit,blank_at,Set.univ_inter,probReal_univ,
      show bits 1 = 0 by simp [bits],sub_zero]
    exact gain_le hM hc hs hd hσ h₂ x
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (μ := Narrow.copies p) (integrable_const (gain M σ))
      Integrable.of_finite h

end CutOverlaps.Dictionary.Packet
