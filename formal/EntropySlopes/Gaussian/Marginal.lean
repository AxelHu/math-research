import EntropySlopes.Gaussian.Fibre
import EntropySlopes.Signal

/-!
# Two independent draws from a finite set

We keep the product alphabet for both observations and use a single
coordinate marginal to evaluate all one-coordinate functionals.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

open EntropyIncrements.Gauss Lattice

namespace Uniform

variable {α Γ : Type*} {D : Finset α}

def flat (D : Finset α) (_ : Bool) (_ : ↥D) := (D.card : ℝ)⁻¹

abbrev law (D : Finset α) := weight (Ω := fun _ => ↥D) (flat D)

theorem card_pos_real (hD : D.Nonempty) : 0 < (D.card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr hD)

theorem flat_pos (hD : D.Nonempty) (j : Bool) (a : ↥D) : 0 < flat D j a :=
  inv_pos.mpr (card_pos_real hD)

theorem flat_sum (hD : D.Nonempty) (j : Bool) : (∑ a, flat D j a) = 1 := by
  simp [flat,mul_inv_cancel₀ (card_pos_real hD).ne']

theorem law_pos (hD : D.Nonempty) (a : Bool → ↥D) : 0 < law D a :=
  weight_pos (flat_pos hD) a

theorem law_sum (hD : D.Nonempty) : (∑ a, law D a) = 1 :=
  weight_sum (flat_sum hD)

theorem marginal (hD : D.Nonempty) (j : Bool) (f : α → ℝ) :
    ∑ a : Bool → ↥D, law D a * f (a j) = (∑ i ∈ D, f i) / D.card := by
  let c := (D.card : ℝ)⁻¹
  have hc : (D.card:ℝ)*c = 1 := mul_inv_cancel₀ (card_pos_real hD).ne'
  have he : ∀ a, law D a = c*c := by
    intro a
    simp only [law,weight,Fintype.prod_bool,flat,c]
  simp_rw [he]
  rw [← mul_sum,← sum_coe_sort D f]
  cases j
  · have hh := (Equiv.boolArrowEquivProd ↥D).sum_comp (fun p => f p.1)
    change (∑ a : Bool → ↥D, f (a false)) = _ at hh
    rw [hh, Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_sum]
    rw [div_eq_mul_inv]
    change _ = _ * c
    linear_combination c * (∑ i : ↥D, f i) * hc
  · have hh := (Equiv.boolArrowEquivProd ↥D).sum_comp (fun p => f p.2)
    change (∑ a : Bool → ↥D, f (a true)) = _ at hh
    rw [hh,Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [div_eq_mul_inv]
    change _ = _ * c
    linear_combination c * (∑ i : ↥D, f i) * hc

def observe (D : Finset α) (j : Bool) (g : α → Γ) (a : Bool → ↥D) := g (a j)

theorem marginal_mass [DecidableEq Γ] (hD : D.Nonempty) (j : Bool) (g : α → Γ) (y : Γ) :
    Lattice.mass (law D) (observe D j g) y = multiplicity D g y / D.card := by
  have h := marginal hD j (fun x => if g x = y then 1 else 0)
  simpa only [Lattice.mass,observe,sum_filter,mul_ite,mul_one,mul_zero,
    sum_boole,multiplicity] using h

end Uniform
end EntropySlopes.Gaussian
