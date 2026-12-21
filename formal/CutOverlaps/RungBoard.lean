import CutOverlaps.RungPair

/-! Data at one test word. The prefix acts by a
similarity. One terminal label is enough for the coarse
part of the estimate. -/

noncomputable section
open Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Transfer

def extent (K : Type*) [Fintype K] := Real.sqrt (Fintype.card K)

theorem extent_nn (K : Type*) [Fintype K] : 0 ≤ extent K := Real.sqrt_nonneg _

theorem enough (K : Type*) [Fintype K] : ∃ B : ℕ, 8*extent K ≤ (2:ℝ)^B :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop (8*extent K))).exists

def width (K : Type*) [Fintype K] := Nat.find (enough K)

theorem room (K : Type*) [Fintype K] : 8*extent K ≤ (2:ℝ)^width K :=
  Nat.find_spec (enough K)

structure Board {K : Type*} [Fintype K] (p : Law (Space K)) where
  L : ℕ
  b : ℕ
  T : ℕ
  ρ : ℝ
  between : 1 ≤ (2:ℝ)^L*ρ ∧ (2:ℝ)^L*ρ ≤ 2
  image : Space K → Space K
  similarity : ∀ x y, dist (image x) (image y) = ρ * dist x y
  coarse : ∃ θ, ∀ i j, ((Dyadic.euclidean K).three θ).cell b (image (p.value i)) =
    ((Dyadic.euclidean K).three θ).cell b (image (p.value j))
  resolved : ∀ i j, image (p.value i) = image (p.value j) ∨
    1/4 < (2:ℝ)^T * dist (image (p.value i)) (image (p.value j))
  read : Readers K
  exact_value : ∀ i θ, read.value θ T (image (p.value i)) = image (p.value i)

namespace Board

variable {K : Type*} [Fintype K] {p : Law (Space K)} (q : Board p)

theorem lower (h : ℕ) (x y : Space K) :
    (2:ℝ)^h * dist x y ≤ 2^(h+q.L) * dist (q.image x) (q.image y) := by
  rw [pow_add,q.similarity,mul_assoc,←mul_assoc ((2:ℝ)^q.L)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left dist_nonneg q.between.1)
    (by positivity)

theorem upper (h : ℕ) (x y : Space K) (small : (2:ℝ)^h*dist x y ≤ extent K) :
    (2:ℝ)^(h+q.L) * dist (q.image x) (q.image y) ≤ 2^(width K)/4 := by
  rw [pow_add,q.similarity]
  have e := mul_le_mul_of_nonneg_right q.between.2
    (by positivity : 0 ≤ (2:ℝ)^h*dist x y)
  linarith only [small,e,room K]

end Board
end CutOverlaps.Dictionary.Transfer
