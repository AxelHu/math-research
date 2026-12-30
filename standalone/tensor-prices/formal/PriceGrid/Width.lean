module

public import PriceGrid.Boundary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Accounting for the directions at the free ports

The moment identity is proved for each projection and its negative,
before integration. The additive linear terms cancel exactly.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Real

variable {J O Z : Type} [Fintype J] [Fintype O] [Fintype Z]
variable {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Fintype (A j)]
variable (g : Layout J O Z) (C : AddSubgroup ((j : J) → A j)) (w : J → ℝ)
variable (P : ∀ j, Port (A j))

/-- Size of the innovation at j, in nats. -/
def gain (j : J) := log (Fintype.card (kernelAt C w j))

/-- Size of the readable exterior quotient at j, in nats. -/
def freeSize (j : J) := log (Fintype.card (Digit C w j))

omit [Fintype O] [Fintype Z] [Fintype J] in
theorem freeSize_eq (j : J) :
    freeSize C w j = log (Fintype.card (A j)) - gain C w j := by
  unfold gain freeSize
  rw [← card_digit_mul_kernel C w j, Nat.cast_mul,
    log_mul (Nat.cast_ne_zero.mpr (Fintype.card_pos.ne'))
      (Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')), add_sub_cancel_right]

include P in
omit [Fintype O] [Fintype Z] in
theorem sum_gain (hw : Function.Injective w) :
    ∑ j, gain C w j = log (Fintype.card C) := by
  rw [card_kernels C w P hw, Nat.cast_prod, Real.log_prod]
  · rfl
  · exact fun _ _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

include P in
omit [Fintype O] [Fintype Z] in
theorem sum_freeSize (hw : Function.Injective w) :
    ∑ j, freeSize C w j = log (alphabetIndex C) := by
  rw [← card_digit_alphabet C w P hw, Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · rfl
  · exact fun _ _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

omit [Fintype J] in
theorem outer_sum (j : J) (f : Z → ℝ) :
    ∑ z : Outer g j, f z.val = (∑ z, f z) - ∑ o, f (g j o) := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun z => z ∈ Set.range (g j)) f
  let e : O ≃ {z : Z // z ∈ Set.range (g j)} := Equiv.ofInjective (g j) (g j).injective
  let _ : Fintype {z : Z // z ∈ Set.range (g j)} := Subtype.fintype _
  have he := e.sum_comp (fun z => f z.val)
  rw [eq_sub_iff_add_eq, add_comm]
  exact (congrArg (· + ∑ z : Outer g j, f z.val) he).trans h

def freeMoment (height : Z → ℝ) :=
  ∑ j, ∑ z : Outer g j, height z.val * freeSize C w j

def codeMoment := ∑ j, w j * gain C w j

include P in
/-- A formula with the translation terms still present. -/
theorem freeMoment_weighted (hw : Function.Injective w) (v : J → ℝ) (u : O → ℝ) (height : Z → ℝ)
    (h : ∀ j o, height (g j o) = u o + v j) :
    freeMoment g C w height =
      ((∑ z, height z) - ∑ o, u o) * log (alphabetIndex C)
      - Fintype.card O * ∑ j, v j * freeSize C w j := by
  have hs (j : J) : (∑ z : Outer g j, height z.val * freeSize C w j) =
      ((∑ z, height z) - ∑ o, u o) * freeSize C w j -
        Fintype.card O * (v j * freeSize C w j) := by
    rw [← Finset.sum_mul, outer_sum]
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  unfold freeMoment
  simp only [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_freeSize C w P hw]

include P in
theorem freeMoment_eq (hw : Function.Injective w) (u : O → ℝ) (height : Z → ℝ)
    (h : ∀ j o, height (g j o) = u o + w j) :
    freeMoment g C w height =
      ((∑ z, height z) - ∑ o, u o) * log (alphabetIndex C)
      - Fintype.card O * ∑ j, w j * freeSize C w j :=
  freeMoment_weighted g C w P hw w u height h

omit [Fintype O] [Fintype Z] [Fintype J] in
theorem injective_neg (hw : Function.Injective w) : Function.Injective (-w) := by
  intro i j e
  exact hw (neg_injective e)

include P in
/-- The two directions, with all unweighted translations eliminated.
This identity can be integrated against any symmetric directional law. -/
theorem paired_moment_weighted (hw : Function.Injective w) (v : J → ℝ)
    (u : O → ℝ) (height : Z → ℝ)
    (h : ∀ j o, height (g j o) = u o + v j) :
    freeMoment g C w height + freeMoment g C (-w) (-height) =
      Fintype.card O * ((∑ j, v j * gain C w j) + ∑ j, (-v) j * gain C (-w) j) := by
  have hn : ∀ j o, (-height) (g j o) = (-u) o + (-v) j := by simp [h, add_comm]
  rw [freeMoment_weighted g C w P hw v u height h,
    freeMoment_weighted g C (-w) P (injective_neg w hw) (-v) (-u) (-height) hn]
  simp only [freeSize_eq, Pi.neg_apply, mul_sub, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  ring

include P in
theorem paired_moment (hw : Function.Injective w) (u : O → ℝ) (height : Z → ℝ)
    (h : ∀ j o, height (g j o) = u o + w j) :
    freeMoment g C w height + freeMoment g C (-w) (-height) =
      Fintype.card O * (codeMoment C w + codeMoment C (-w)) :=
  paired_moment_weighted g C w P hw w u height h

end PhasePrices.Grid
