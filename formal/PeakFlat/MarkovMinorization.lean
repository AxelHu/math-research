import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! Finite-state Markov estimates used after the localized phase gauge.
A lower minorization controls the contraction on the zero-mean subspace. -/
noncomputable section
namespace PeakFlat.MarkovMinorization
open Finset Filter Topology
variable {S : Type*} [Fintype S]

def weighted (w : S → ℝ) (v : S → ℂ) : ℂ := ∑ i, (w i:ℂ)*v i

def step (P : S → S → ℝ) (v : S → ℂ) (i : S) : ℂ := weighted (P i) v

theorem weighted_norm (w : S → ℝ) (v : S → ℂ) (hw : ∀ i, 0≤w i) :
    ‖weighted w v‖ ≤ (∑ i,w i)*‖v‖ := by
  unfold weighted
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact sum_le_sum (fun i _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (hw i))

theorem row_norm (P : S → S → ℝ) (v : S → ℂ)
    (hP : ∀ i j, 0≤P i j) (hMass : ∀ i, ∑ j,P i j=1) : ‖step P v‖≤‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa only [step,hMass,one_mul] using weighted_norm (P i) v (hP i)

theorem minorized_center_contract (P : S → S → ℝ) (π : S → ℝ) (v : S → ℂ)
    {δ : ℝ} (hδ : δ≤1) (hP : ∀ i j, δ*π j≤P i j)
    (hπ : ∑ j,π j=1) (hMass : ∀ i,∑ j,P i j=1) (hCenter : weighted π v=0) :
    ‖step P v‖≤(1-δ)*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hδ) (norm_nonneg _))).mpr
  intro i
  let w j := P i j-δ*π j
  have hW : ∀ j,0≤w j := fun j => sub_nonneg.mpr (hP i j)
  have hWM : ∑ j,w j=1-δ := by
    simp only [w,sum_sub_distrib,←mul_sum,hπ,hMass,mul_one]
  have heq : weighted w v=step P v i := by
    suffices H : weighted w v=step P v i-(δ:ℂ)*weighted π v by simpa [hCenter] using H
    unfold weighted step
    simp only [weighted,w,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
  rw [←heq]
  simpa only [hWM] using weighted_norm w v hW

theorem forced_geometric_induction (y : ℕ → ℝ) {a q σ E B : ℝ}
    (ha : 0≤a) (hq : 0≤q) (hqσ : q≤σ) (hE : 0≤E)
    (hB : y 0≤B) (hBσ : a*B+E≤σ*B)
    (hStep : ∀ n, y (n+1)≤a*y n+E*q^n) :
    ∀ n, y n≤B*σ^n := by
  intro n
  induction n with
  | zero => simpa using hB
  | succ n ih =>
      have H := add_le_add (mul_le_mul_of_nonneg_left ih ha)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqσ n) hE)
      have H' := mul_le_mul_of_nonneg_right hBσ (pow_nonneg (hq.trans hqσ) n)
      refine (hStep n).trans (H.trans ?_)
      calc
        a*(B*σ^n)+E*σ^n = (a*B+E)*σ^n := by ring
        _ ≤ (σ*B)*σ^n := H'
        _ = B*σ^(n+1) := by rw [pow_succ]; ring

#print axioms minorized_center_contract
#print axioms forced_geometric_induction
end PeakFlat.MarkovMinorization
