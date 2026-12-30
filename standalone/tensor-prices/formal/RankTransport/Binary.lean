module
public import RankTransport.Generating

/-!
# Independent binary reference laws

A word indicates failures, so false denotes a successful observation.
The zero-error coordinates are forced to be false when evaluating
the constrained dual functional.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {I : Type*} [Fintype I] [DecidableEq I]

def letter (z : ℝ) (b : Bool) := if b then z else 1 - z

def binary (s : I → ℝ) (x : I → Bool) := ∏ i, letter (s i) (x i)

def bit (b : Bool) : ℝ := if b then 1 else 0

def zeroWord (I : Type*) := fun _ : I => false

def allowed (b : I → ℝ) (x : I → Bool) := ∀ i, b i = 0 → x i = false

def restricted (b s : I → ℝ) (x : I → Bool) :=
  if allowed b x then binary s x else 0

def penalty (w : I → ℝ) (x : I → Bool) := ∑ i, w i * bit (x i)

def weight (w : I → ℝ) (x : I → Bool) := 1 + penalty w x

def expense (b w : I → ℝ) := 1 + ∑ i, b i * w i

def response (b s w : I → ℝ) :=
  ∑ x, restricted b s x * (weight w x)⁻¹

def objective (b s w : I → ℝ) := expense b w * response b s w

lemma bit_nn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]

lemma letter_nonneg (z : ℝ) (h₁ : 0 ≤ z) (h₂ : z ≤ 1) (c : Bool) :
    0 ≤ letter z c := by
  cases c <;> simp [letter, h₁, h₂]

omit [DecidableEq I] in
lemma binary_nn (s : I → ℝ) (h₁ : ∀ i, 0 ≤ s i) (h₂ : ∀ i, s i ≤ 1)
    (x : I → Bool) : 0 ≤ binary s x := by
  exact prod_nonneg fun i _ => letter_nonneg _ (h₁ i) (h₂ i) _

lemma binary_total (s : I → ℝ) : (∑ x, binary s x) = 1 := by
  unfold binary
  rw [← Fintype.prod_sum (fun i => letter (s i))]
  simp [letter]

omit [DecidableEq I] in
lemma restricted_zero (b s : I → ℝ) :
    restricted b s (zeroWord I) = ∏ i, (1 - s i) := by
  simp [restricted, allowed, binary, letter, zeroWord]

omit [DecidableEq I] in
lemma restricted_nn (b s : I → ℝ) (h₁ : ∀ i, 0 ≤ s i) (h₂ : ∀ i, s i ≤ 1)
    (x : I → Bool) : 0 ≤ restricted b s x := by
  unfold restricted
  split
  · exact binary_nn s h₁ h₂ x
  exact le_rfl

omit [DecidableEq I] in
lemma restricted_zero_pos (b s : I → ℝ) (h : ∀ i, s i < 1) :
    0 < restricted b s (zeroWord I) := by
  rw [restricted_zero]
  exact prod_pos fun i _ => sub_pos.mpr (h i)

omit [DecidableEq I] in
lemma weight_origin (w : I → ℝ) : weight w (zeroWord I) = 1 := by
  simp [weight, penalty, zeroWord, bit]

omit [DecidableEq I] in
lemma penalty_nn {w : I → ℝ} (hw : 0 ≤ w) (x : I → Bool) : 0 ≤ penalty w x :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (bit_nn _)

omit [DecidableEq I] in
lemma weight_pos {w : I → ℝ} (hw : 0 ≤ w) (x : I → Bool) : 0 < weight w x :=
  add_pos_of_pos_of_nonneg zero_lt_one (penalty_nn hw x)

omit [DecidableEq I] in
lemma expense_pos {b w : I → ℝ} (hb : ∀ i, 0 ≤ b i) (hw : 0 ≤ w) :
    0 < expense b w :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => mul_nonneg (hb i) (hw i))

def evalProduct (t : I → ℝ) (x : I → Bool) := ∏ i, if x i then t i else 1

lemma binary_product (s t : I → ℝ) :
    (∑ x, binary s x * evalProduct t x) = ∏ i, ((1 - s i) * (1 - t i) + t i) := by
  simp only [binary, evalProduct, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (v : Bool) => letter (s i) v * (if v then t i else 1))]
  refine prod_congr rfl fun i _ => ?_
  simp [letter]
  ring

variable {Ω : Type*} [Fintype Ω]

def word (g : Ω → I → Prop) (x : Ω) (i : I) : Bool := if g x i then false else true

lemma bounded_product (P : Ω → ℝ) (g : Ω → I → Prop)
    (s t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (h : ∀ T, hits P g T ≤ ∏ i ∈ T, (1 - s i)) :
    (∑ x, P x * evalProduct t (word g x)) ≤ ∑ x, binary s x * evalProduct t x := by
  rw [binary_product]
  have he (x : Ω) : evalProduct t (word g x) =
      ∏ i, (((if g x i then (1 : ℝ) else 0) * (1 - t i)) + t i) := by
    refine prod_congr rfl fun i _ => ?_
    by_cases hx : g x i <;> simp [word, hx]
  simp only [he,prod_add,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun T _ => ?_
  have hm := h T
  rw [← hits_prod] at hm
  simp only [← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (prod_nonneg fun i _ => sub_nonneg.mpr (ht' i))) (prod_nonneg fun i _ => ht i)

end
end PhasePrices.RankTransport
