module
public import RankTransport.Dominance

/-!
# Hamming layers and low-support affine tests
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

def ones (x : I → Bool) : Finset I := univ.filter fun i => x i = true

def indicatorBits (S : Finset I) (i : I) : Bool := if i ∈ S then true else false

omit [DecidableEq I] in
lemma mem_ones (x : I → Bool) (i : I) : i ∈ ones x ↔ x i = true := by simp [ones]

lemma ones_indicator (S : Finset I) : ones (indicatorBits S) = S := by
  ext i
  simp [mem_ones,indicatorBits]

lemma indicator_ones (x : I → Bool) : indicatorBits (ones x) = x := by
  funext i
  simp [indicatorBits,mem_ones]

lemma layer_card (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :
    #{x : I → Bool | (ones x).card = k} = (Fintype.card I).choose k := by
  rw [← card_univ,← card_powersetCard]
  refine card_bij (fun x _ => ones x) ?_ ?_ ?_
  · exact fun x hx => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ he
    simpa only [indicator_ones] using congrArg indicatorBits he
  intro S hS
  exact ⟨indicatorBits S,mem_filter.mpr
    ⟨mem_univ _,by rw [ones_indicator]; exact (mem_powersetCard.mp hS).2⟩,ones_indicator _⟩

lemma layer_sum (I : Type*) [Fintype I] [DecidableEq I] (f : ℕ → ℝ) (k : ℕ) :
    (∑ x : I → Bool, if (ones x).card = k then f (ones x).card else 0) =
      ((Fintype.card I).choose k : ℝ) * f k := by
  rw [← sum_filter,← layer_card,← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2

lemma three_layers (I : Type*) [Fintype I] [DecidableEq I] (f : ℕ → ℝ)
    (hs : ∀ k : ℕ, 3 ≤ k → f k = 0) :
    (∑ x : I → Bool, f (ones x).card) =
    f 0 + Fintype.card I * f 1 + ((Fintype.card I).choose 2 : ℝ) * f 2 := by
  have he (k : ℕ) : f k = (if k = 0 then f k else 0) +
      (if k = 1 then f k else 0) + (if k = 2 then f k else 0) := by
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega with h|h|h|h
    · simp [h]
    · simp [h]
    · simp [h]
    simp [hs k h]
  calc
    _ = ∑ x : I → Bool, ((if (ones x).card = 0 then f (ones x).card else 0) +
      (if (ones x).card = 1 then f (ones x).card else 0) +
      (if (ones x).card = 2 then f (ones x).card else 0)) := sum_congr rfl fun x _ => he _
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,layer_sum,layer_sum,layer_sum]
      simp

omit [DecidableEq I] in
lemma ones_count (x : I → Bool) : ((ones x).card : ℝ) = ∑ i, bit (x i) := by
  simp [ones,bit,sum_boole]

def clipped (t : ℝ) (x : I → Bool) := max (t - (ones x).card) 0

omit [DecidableEq I] in
lemma clip_nn (t : ℝ) (x : I → Bool) : 0 ≤ clipped t x := le_max_right _ _

omit [DecidableEq I] in
lemma clip_smaller (t : ℝ) : smaller (clipped (I := I) t) := by
  intro x y h
  have he : ones x ⊆ ones y := fun i hi => (mem_ones _ _).mpr (h i ((mem_ones _ _).mp hi))
  exact max_le_max (sub_le_sub_left (Nat.cast_le.mpr (card_le_card he)) _) le_rfl

omit [DecidableEq I] in
lemma sq_clip_smaller (t : ℝ) : smaller (fun x : I → Bool => clipped t x ^ 2) :=
  fun x y h => pow_le_pow_left₀ (clip_nn _ _) (clip_smaller t x y h) 2

lemma mean_clip (I : Type*) [Fintype I] [DecidableEq I] :
    fairAverage (clipped (I := I) 2) =
      (1 / 2 : ℝ) ^ Fintype.card I * (Fintype.card I + 2) := by
  have h := three_layers I (fun k => max (2 - (k : ℝ)) 0) (by
    intro k hk
    exact max_eq_right (by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]))
  rw [fairAverage]
  unfold clipped
  rw [h]
  norm_num
  ring

lemma mean_sq_clip (I : Type*) [Fintype I] [DecidableEq I] (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 3) :
    fairAverage (fun x : I → Bool => clipped t x ^ 2) =
      (1/2 : ℝ) ^ Fintype.card I *
      (t ^ 2 + Fintype.card I * (t - 1) ^ 2 + ((Fintype.card I).choose 2 : ℝ) * (t - 2) ^ 2) := by
  have h := three_layers I (fun k => max (t - (k : ℝ)) 0 ^ 2) (by
    intro k hk
    rw [max_eq_right (by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk])]
    norm_num)
  unfold fairAverage clipped
  rw [h]
  norm_num [max_eq_left (by linarith : 0 ≤ t),max_eq_left (by linarith : 0 ≤ t - 1),
    max_eq_left (by linarith : 0 ≤ t - 2)]

end
end PhasePrices.RankTransport
