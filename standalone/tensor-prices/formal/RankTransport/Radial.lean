module
public import RankTransport.Odd

/-!
# Symmetric binary laws supported on the first three layers
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

def radial (I : Type*) [Fintype I] (f : ℕ → ℝ) (x : I → Bool) := f (ones x).card

omit [DecidableEq I] in
lemma radial_invariant (f : ℕ → ℝ) (e : I ≃ I) (x : I → Bool) :
    radial I f (x ∘ e) = radial I f x := by
  have he : ((ones (x ∘ e)).card : ℝ) = (ones x).card := by
    rw [ones_count,ones_count]
    exact Equiv.sum_comp e (fun j => bit (x j))
  exact congrArg f (Nat.cast_injective (R := ℝ) he)

lemma radial_balance (f : ℕ → ℝ) (i j : I) :
    meanBit (radial I f) id i = meanBit (radial I f) id j := by
  let e := Equiv.swap i j
  let E : (I → Bool) ≃ (I → Bool) := ⟨fun x => x ∘ e,fun x => x ∘ e.symm,
    fun x => by funext a; simp,fun x => by funext a; simp⟩
  unfold meanBit
  symm
  refine (sum_congr rfl (g := fun x => radial I f (E x) * bit (E x i)) ?_).trans
    (Equiv.sum_comp E (fun y => radial I f y * bit (y i)))
  intro x _
  change radial I f x * bit (x j) = radial I f (x ∘ e) * bit ((x ∘ e) i)
  rw [radial_invariant,Function.comp_apply,show e i = j from Equiv.swap_apply_left i j]

lemma radial_mean (f : ℕ → ℝ) (h : ∑ x : I → Bool, f (ones x).card * (ones x).card = 1)
    (i : I) : meanBit (radial I f) id i = oneError I i := by
  have hp : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [oneError,eq_div_iff hp,mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  calc
    _ = ∑ j, meanBit (radial I f) id j := sum_congr rfl fun j _ => radial_balance f i j
    _ = 1 := by
      unfold meanBit
      rw [sum_comm]
      simp only [id_eq,← mul_sum,← ones_count]
      exact h

omit [DecidableEq I] in
lemma radial_descending (f : ℕ → ℝ) (h : ∀ n, f (n+1) ≤ f n)
    (i : I) [DecidableEq I] (x : I → Bool) (hi : x i = true) :
    radial I f x ≤ radial I f (toggle i x) := by
  have he : ones (toggle i x) = (ones x).erase i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [mem_ones,toggle_same,hi]
    simp [mem_ones,hj,toggle_other i j x hj]
  have hm : i ∈ ones x := (mem_ones _ _).mpr hi
  have hu : (ones x).card = (ones (toggle i x)).card + 1 := by
    rw [he,card_erase_of_mem hm]
    exact (Nat.sub_add_cancel (card_pos.mpr ⟨i,hm⟩)).symm
  unfold radial
  rw [hu]
  exact h _

def massScale (n : ℕ) (a : ℝ) := 2 + n * a

def layerDensity (n : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | 2 => (pairCount n)⁻¹
  | _ => 0

def lowShape (n : ℕ) (a : ℝ) (k : ℕ) := layerDensity n a k / massScale n a

def lowLaw (I : Type*) [Fintype I] (a : ℝ) := radial I (lowShape (Fintype.card I) a)

lemma low_far (n : ℕ) (a : ℝ) (k : ℕ) (hk : 3 ≤ k) : lowShape n a k = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm,lowShape]
  simp [layerDensity]

lemma layer_mono (n : ℕ) (a : ℝ)
    (hh : 0 < pairCount n) (ha : (pairCount n)⁻¹ ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    layerDensity n a (k+1) ≤ layerDensity n a k := by
  cases k with
  | zero => exact ha1
  | succ k =>
    cases k with
    | zero => exact ha
    | succ k =>
      cases k with
      | zero => exact (inv_pos.mpr hh).le
      | succ k => exact le_rfl

end
end PhasePrices.RankTransport
