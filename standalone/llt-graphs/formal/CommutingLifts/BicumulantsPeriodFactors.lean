module
public import CommutingLifts.BicumulantsEmpty

/-!
# The ordinary factors and the simultaneous q-integer refinements
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open AddMonoidAlgebra

def q : Bivar := single (1,0) 1
def t : Bivar := single (0,1) 1

def bracket (z : Bivar) (n : ℕ) : Bivar := ∑ i ∈ range n, z ^ i

theorem q_power (n : ℕ) : q ^ n = single (n,0) 1 := by
  rw [q,single_pow,one_pow]
  have he : n • ((1,0) : Bi) = (n,0) := by ext <;> simp
  rw [he]

theorem t_power (n : ℕ) : t ^ n = single (0,n) 1 := by
  rw [t,single_pow,one_pow]
  have he : n • ((0,1) : Bi) = (0,n) := by ext <;> simp
  rw [he]

theorem factor_ne_zero (m : Bi) (h : m ≠ 0) : single m (1:ℤ) - 1 ≠ (0 : Bivar) := by
  intro he
  have ht := congrArg (fun f : Bivar => f.coeff m) (sub_eq_zero.mp he)
  simp [one_def,coeff_single,h] at ht

variable {h v : ℕ} (d : Fin h → ℕ) (e : Fin v → ℕ)

theorem denominator_ne (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j) : denominator d e ≠ 0 := by
  rw [denominator]
  apply mul_ne_zero
  · exact prod_ne_zero_iff.mpr fun i _ =>
      factor_ne_zero _ (fun h => (hd i).ne' (congrArg Prod.fst h))
  · exact prod_ne_zero_iff.mpr fun j _ =>
      factor_ne_zero _ (fun h => (he j).ne' (congrArg Prod.snd h))

theorem denominator_eq :
    denominator d e = ((q-1)^h * (t-1)^v) *
      ((∏ i, bracket q (d i)) * ∏ j, bracket t (e j)) := by
  have hs (z : Bivar) (n : ℕ) : z^n - 1 = (z-1) * bracket z n :=
    (mul_geom_sum z n).symm
  simp only [denominator,← q_power,← t_power,hs,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin]
  rw [mul_mul_mul_comm]

end Bicumulants

end
end CommutingLifts
