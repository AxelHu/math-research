import ConditionalPowers.Characteristic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact characteristic function of independent retained histories
at a common block, and the near-zero bound. Individual laws may all
differ and there is no independence between time-blocks. -/
noncomputable section
namespace ConditionalPowers.CopyFourier
open Finset Real
variable {I J : Type*} [Fintype I] [Fintype J]

def charPhase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

theorem charPhase_sum (x : J→ℝ) :
    charPhase (∑ j,x j) = ∏ j,charPhase (x j) := by
  simp only [charPhase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem product_charPhase [DecidableEq J] (p x : J→I→ℝ) :
    (∑ w : J→I, (∏ j,(p j (w j):ℂ))*charPhase (∑ j,x j (w j))) =
      ∏ j,∑ i,(p j i:ℂ)*charPhase (x j i) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [charPhase_sum,Finset.prod_mul_distrib]

theorem copies_char_bound [DecidableEq J] (p x : J→I→ℝ)
    (hp : ∀ j i,0≤p j i) (h1 : ∀ j, ∑ i,p j i=1)
    (hm : ∀ j, ∑ i,p j i*x j i=0)
    (hd : ∀ j i a, |x j i-x j a|≤π) :
    ‖∑ w : J→I, (∏ j,(p j (w j):ℂ))*charPhase (∑ j,x j (w j))‖^2 ≤
      exp (-(4/π^2)*∑ j, ∑ i,p j i*(x j i)^2) := by
  rw [product_charPhase,norm_prod,← Finset.prod_pow,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro j _
    positivity
  · intro j _
    exact ConditionalPowers.gaussian_characteristic (p j) (x j) (hp j) (h1 j) (hm j) (hd j)

/-- The loss from at least half the nondeficient copies is uniform
after the input phases have been scaled by 1/sqrt(number of copies). -/
theorem normalized_good_copies [DecidableEq J] (p x : J→I→ℝ) (G : Finset J)
    (hp : ∀ j i,0≤p j i) (h1 : ∀ j,∑ i,p j i=1)
    (hm : ∀ j,∑ i,p j i*x j i=0)
    (hd : ∀ j i a,|x j i-x j a|≤π)
    (m : ℝ) (hm₀ : 0≤m) (hJ : 0<(Fintype.card J:ℝ)) (hG : (Fintype.card J:ℝ)/2≤G.card)
    (hVar : ∀ j∈G, m/(Fintype.card J:ℝ)≤∑ i,p j i*(x j i)^2) :
    ‖∑ w : J→I, (∏ j,(p j (w j):ℂ))*charPhase (∑ j,x j (w j))‖^2 ≤ exp (-(2/π^2)*m) := by
  have hb : m/2≤∑ j, ∑ i,p j i*(x j i)^2 := by
    calc
      _ = ((Fintype.card J:ℝ)/2)*(m/(Fintype.card J:ℝ)) := by field_simp
      _ ≤ (G.card:ℝ)*(m/(Fintype.card J:ℝ)) :=
        mul_le_mul_of_nonneg_right hG (div_nonneg hm₀ hJ.le)
      _ = ∑ _j∈G,m/(Fintype.card J:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ j∈G,∑ i,p j i*(x j i)^2 := Finset.sum_le_sum hVar
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        Finset.sum_nonneg fun i _=>mul_nonneg (hp j i) (sq_nonneg _)
  refine (copies_char_bound p x hp h1 hm hd).trans (exp_le_exp.mpr ?_)
  have hπ : 0≤(4:ℝ)/π^2 := by positivity
  have H := mul_le_mul_of_nonneg_left hb hπ
  calc
    _ ≤ -(4/π^2)*(m/2) := by linarith
    _ = _ := by ring

end ConditionalPowers.CopyFourier
