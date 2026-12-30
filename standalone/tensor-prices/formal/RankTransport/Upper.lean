module
public import RankTransport.Laplace

/-!
# The Hellinger dual upper bound, including zero-error observations
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


open PhasePrices.SquareRepair

variable {I Ω : Type*} [Fintype Ω]

def meanBit (P : Ω → ℝ) (x : Ω → I → Bool) (i : I) :=
  ∑ z, P z * bit (x z i)

lemma mean_word (P : Ω → ℝ) (g : Ω → I → Prop) (i : I) :
    meanBit P (word g) i = ∑ z, if g z i then 0 else P z := by
  unfold meanBit
  refine sum_congr rfl fun z _ => ?_
  by_cases h : g z i <;> simp [word,h,bit]

lemma supported_allowed (P : Ω → ℝ) (x : Ω → I → Bool) (b : I → ℝ)
    (hp : ∀ z, 0 ≤ P z) (hm : ∀ i, meanBit P x i ≤ b i) (z : Ω) (hz : P z ≠ 0) :
    allowed b (x z) := by
  intro i hi
  have h := single_le_sum (f := fun a => P a * bit (x a i))
    (fun a _ => mul_nonneg (hp a) (bit_nn _)) (mem_univ z)
  have he := (h.trans (hm i)).trans_eq hi
  cases hv : x z i
  · rfl
  simp [hv,bit] at he
  exact False.elim (hz (le_antisymm he (hp _)))

variable [Fintype I]

lemma expense_bound (P : Ω → ℝ) (x : Ω → I → Bool) (b w : I → ℝ)
    (hP : ∑ z, P z = 1) (hw : 0 ≤ w) (hm : ∀ i, meanBit P x i ≤ b i) :
    ∑ z, P z * weight w (x z) ≤ expense b w := by
  simp only [weight, penalty, expense, mul_add, mul_one, mul_sum, sum_add_distrib, hP]
  rw [sum_comm]
  refine add_le_add_right (sum_le_sum fun i _ => ?_) _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hm i) (hw i))
  unfold meanBit
  rw [sum_mul]
  refine sum_congr rfl fun z _ => ?_
  ring

variable [DecidableEq I]

theorem objective_upper (μ ν : Ω → ℝ) (g : Ω → I → Prop)
    (b s w : I → ℝ) (hw : 0 ≤ w)
    (hm : ∀ i, meanBit μ (word g) i ≤ b i)
    (hh : ∀ T, hits ν g T ≤ ∏ i ∈ T, (1 - s i))
    (hμ : ∀ z, 0 ≤ μ z) (hν : ∀ z, 0 ≤ ν z) (hμ1 : ∑ z, μ z = 1) :
    (affinity μ ν) ^ 2 ≤ objective b s w := by
  let ν' := fun z => if allowed b (word g z) then ν z else 0
  have hn (z : Ω) : 0 ≤ ν' z := by unfold ν'; split; exact hν _; exact le_rfl
  have heq : affinity μ ν = affinity μ ν' := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : μ z = 0
    · simp [h]
    simp only [ν',ite_eq_left (supported_allowed μ (word g) b hμ hm z h)]
  rw [heq]
  have hcs := weighted_cs μ ν' (fun z => (weight w (word g z))⁻¹)
    hμ hn (fun _ => inv_pos.mpr (weight_pos hw _))
  simp only [inv_inv] at hcs
  have he := expense_bound μ (word g) b w hμ1 hw hm
  have hL := hLaplace ν g b s w hw hh
  refine hcs.trans (mul_le_mul he hL ?_ ?_)
  · exact sum_nonneg fun z _ => mul_nonneg (hn z) (inv_pos.mpr (weight_pos hw _)).le
  exact (sum_nonneg fun z _ => mul_nonneg (hμ z) (weight_pos hw _).le).trans he

end
end PhasePrices.RankTransport
