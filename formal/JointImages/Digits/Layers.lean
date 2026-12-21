import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Exact layers for real linear forms

Use formal exponent vectors even if their real evaluations coincide. This
avoids any rational-independence or separation requirement on the coefficients.
The coordinates on a layer need only be bounded nonnegative integers.
-/

open Finset
noncomputable section
namespace JointImages.Digits

/-- All actual outputs, counting equality in the real numbers. -/
def outputs {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ) (A : Finset ℝ) :
    Finset ℝ :=
  univ.image fun x : I → ↥A => ∑ i, c i * (x i : ℝ)

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The box of monomials uses a bound on the individual exponents. -/
abbrev Box (J : Type*) (h : ℕ) := J → Fin (h + 1)

def mono (c : J → ℝ) {h : ℕ} (e : Box J h) : ℝ :=
  ∏ j, c j ^ (e j).val

def shift (a : J) {h : ℕ} (e : Box J h) : Box J (h + 1) :=
  fun j => ⟨(e j).val + if j = a then 1 else 0, by
    have hj := (e j).isLt
    split <;> omega⟩

omit [Fintype J] in
theorem shift_injective (a : J) (h : ℕ) :
    Function.Injective (shift a : Box J h → _) := by
  intro x y hxy
  funext j
  have := congrArg Fin.val (congrFun hxy j)
  exact Fin.ext (Nat.add_right_cancel this)

theorem mono_shift (c : J → ℝ) (a : J) {h : ℕ} (e : Box J h) :
    mono c (shift a e) = mono c e * c a := by
  simp only [mono, shift, pow_add, prod_mul_distrib]
  congr 1
  simp

/-- A box of integer coefficient arrays. -/
def layer (c : J → ℝ) (h B : ℕ) : Finset ℝ :=
  univ.image fun w : Box J h → Fin (B + 1) =>
    ∑ e, ((w e).val : ℝ) * mono c e

theorem card_layer_le (c : J → ℝ) (h B : ℕ) :
    (layer c h B).card ≤ (B + 1) ^ ((h + 1) ^ Fintype.card J) := by
  unfold layer
  refine card_image_le.trans ?_
  simp [Box]

theorem two_le_card_layer (c : J → ℝ) (h B : ℕ) (hB : 0 < B) :
    2 ≤ (layer c h B).card := by
  have hzero : 0 ∈ layer c h B := by
    exact mem_image.mpr ⟨fun _ => ⟨0, by omega⟩, mem_univ _, by simp⟩
  have hone : 1 ∈ layer c h B := by
    let z : Box J h := fun _ => 0
    let w : Box J h → Fin (B + 1) := fun e =>
      if e = z then ⟨1, by omega⟩ else 0
    refine mem_image.mpr ⟨w, mem_univ _, ?_⟩
    rw [sum_eq_single z]
    · simp [w, mono, z]
    · intro e _ he
      simp [w, he]
    · simp
  exact one_lt_card.mpr ⟨0, hzero, 1, hone, zero_ne_one⟩

/-- Multiplication by one of the generators is an injective shift of the
formal indices. No injectivity of evaluation is needed. -/
theorem mul_layer (c : J → ℝ) {h B : ℕ} (a : J) {x : ℝ}
    (hx : x ∈ layer c h B) : c a * x ∈ layer c (h + 1) B := by
  obtain ⟨w, _, rfl⟩ := mem_image.mp hx
  let f : Box J h → Box J (h + 1) := shift a
  have hf : Function.Injective f := shift_injective a h
  let v := Function.extend f w (fun _ => 0)
  refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
  rw [mul_sum]
  symm
  refine sum_of_injOn f hf.injOn (fun _ _ => mem_univ _) ?_ ?_
  · intro e _ he
    have hn : ¬∃ b, f b = e := by
      rintro ⟨b, rfl⟩
      exact he ⟨b, mem_univ _, rfl⟩
    simp [v, Function.extend_apply', hn]
  · intro e _
    have hv : v (f e) = w e := hf.extend_apply w _ e
    rw [hv, show mono c (f e) = _ from mono_shift c a e]
    ring

theorem sum_layer (c : J → ℝ) {h B : ℕ} {I : Type*} [Fintype I]
    (x : I → ℝ) (hx : ∀ i, x i ∈ layer c h B) {B' : ℕ}
    (hB' : Fintype.card I * B ≤ B') :
    ∑ i, x i ∈ layer c h B' := by
  have hw (i : I) : ∃ w : Box J h → Fin (B + 1),
      ∑ e, ((w e).val : ℝ) * mono c e = x i := by
    obtain ⟨w, _, he⟩ := mem_image.mp (hx i)
    exact ⟨w, he⟩
  choose w hw using hw
  let v : Box J h → Fin (B' + 1) := fun e =>
    ⟨∑ i, (w i e).val, Nat.lt_succ_of_le (calc
      _ ≤ ∑ _i : I, B := sum_le_sum fun i _ => Nat.lt_succ_iff.mp (w i e).isLt
      _ = Fintype.card I * B := by simp
      _ ≤ B' := hB')⟩
  refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
  simp only [v, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hw i

end JointImages.Digits
