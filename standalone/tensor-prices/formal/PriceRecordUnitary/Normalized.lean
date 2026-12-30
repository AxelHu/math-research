module

public import PriceRecordUnitary.Realize

/-! A rectangular record on two copies of an input set A has |A|²
basis terms and amplitude 1/|A|. The whole-word gate identities already
force the cardinalities of the two sets to agree. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

variable {J A B C D : Type*} [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {R : A → A → J → C} {S : B → B → J → D}
  {f : A → A → UnitAddCircle} {g : B → B → UnitAddCircle}
  {U V : Gate A B} {M N : J → Gate C D}

theorem Gate.card_eq (U : Gate A B) : Fintype.card A = Fintype.card B := by
  have h : (Fintype.card A : ℂ) = (Fintype.card B : ℂ) := by
    calc
      _ = ∑ a, ∑ b, star (U.M b a) * U.M b a := by
        simp only [U.column]
        simp
      _ = ∑ b, (U.M * U.Mᴴ) b b := by
        rw [sum_comm]
        simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm (star _)]
      _ = _ := by simp [U.row]
  exact_mod_cast h

def NormalMaps (R : A → A → J → C) (S : B → B → J → D)
    (f : A → A → UnitAddCircle) (g : B → B → UnitAddCircle)
    (U V : Gate A B) (M N : J → Gate C D) : Prop :=
  ∀ p q, U.M * ((Fintype.card A : ℂ)⁻¹ • input R f M N p q) * V.Mᵀ =
    (Fintype.card B : ℂ)⁻¹ • output S g p q

theorem normal_iff [Nonempty A] :
    NormalMaps R S f g U V M N ↔ Maps R S f g U V M N := by
  have hc : (Fintype.card A : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  unfold NormalMaps Maps
  simp only [← U.card_eq,Matrix.mul_smul,Matrix.smul_mul,smul_right_inj hc]

/-- Expanded ket coefficient formula. The two outer indices z,w refer
to the entire words. The paired-letter indices p,q are independent. -/
theorem normal_iff_entries :
    NormalMaps R S f g U V M N ↔
    ∀ (p q : J → D) (z w : B),
      (∑ y, (∑ x, U.M z x * ((Fintype.card A : ℂ)⁻¹ *
        (wave (f x y) * ∏ j, (M j).M (p j) (R x y j) * (N j).M (q j) (R x y j)))) *
        V.M w y) =
      (Fintype.card B : ℂ)⁻¹ * (if S z w = p ∧ S z w = q then wave (g z w) else 0) := by
  constructor
  · intro h p q z w
    have he := congrArg (fun m : Matrix B B ℂ => m z w) (h p q)
    simpa only [Matrix.mul_apply,Matrix.smul_apply,Matrix.transpose_apply,
      input,output,Matrix.of_apply,smul_eq_mul] using he
  · intro h p q
    apply Matrix.ext
    intro z w
    simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.transpose_apply,
      input,output,Matrix.of_apply,smul_eq_mul]
    exact h p q z w

end PhasePrices.RecordUnitary
