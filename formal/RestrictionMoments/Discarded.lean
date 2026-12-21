import RestrictionMoments.Representative

/-!
# Charging discarded Fourier weights to non-pair collisions
-/

namespace RestrictionMoments

noncomputable section
open Finset
open scoped Classical

variable {I W : Type*} [Fintype I] [Fintype W]

def frequency (a : W → I → ℤ) (i : W) : ℤ := ∑ j, a i j

def collision (a : W → I → ℤ) (v : W → ℝ) (i : W) :=
  ∑ j ∈ (fibre (frequency a) (frequency a i)).filter
    (fun j => ¬ Matched (a i) (a j)), v i * v j

def remainder (a : W → I → ℤ) (v : W → ℝ) (b : W → W) (i : W) :=
  if SameClass (a i) (a (b i)) then 0 else v i

theorem charge_one {a : W → I → ℤ} {v : W → ℝ} {b : W → W}
    (ha : ∀ i, Reduced (a i)) (hv : ∀ i, 0 ≤ v i)
    (hb : ∀ i, frequency a (b i) = frequency a i) (hm : ∀ i, v i ≤ v (b i)) (i : W) :
    remainder a v b i ^ 2 ≤ collision a v i := by
  unfold remainder collision
  split
  · rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sum_nonneg fun j _ => mul_nonneg (hv i) (hv j)
  · rename_i h
    rw [sq]
    refine (mul_le_mul_of_nonneg_left (hm i) (hv i)).trans ?_
    have hne : ¬ Matched (a i) (a (b i)) := fun h' => h (h'.same_class (ha i))
    exact single_le_sum (f := fun j => v i * v j)
      (fun j _ => mul_nonneg (hv i) (hv j))
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hb i⟩, hne⟩)

theorem fibre_squares (f : W → ℤ) (v : W → ℝ) (M : ℕ)
    (hM : ∀ k, (fibre f k).card ≤ M) :
    (∑ k ∈ univ.image f, (∑ j ∈ fibre f k, v j)^2) ≤ (M : ℝ) * ∑ i, v i^2 := by
  have hm : ∀ i ∈ (univ : Finset W), f i ∈ univ.image f :=
    fun i hi => mem_image_of_mem f hi
  rw [← sum_fiberwise_of_maps_to hm (fun i => v i^2), mul_sum]
  refine sum_le_sum fun k _ => ?_
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hM k)) (sum_nonneg fun i _ => sq_nonneg (v i)))

theorem representative_bound {a : W → I → ℤ} {v : W → ℝ} {M : ℕ}
    (ha : ∀ i, Reduced (a i)) (hv : ∀ i, 0 ≤ v i)
    (hM : ∀ k, (fibre (frequency a) k).card ≤ M) :
    ∃ b : W → W, (∀ i, frequency a (b i) = frequency a i) ∧ (∀ i, v i ≤ v (b i)) ∧
      (∀ i j, frequency a i = frequency a j → b i = b j) ∧
      (∑ k ∈ univ.image (frequency a),
          (∑ j ∈ fibre (frequency a) k, remainder a v b j)^2) ≤
        (M : ℝ) * ∑ i, collision a v i := by
  obtain ⟨b, hb, hm, hs⟩ := best_in_each_fibre (frequency a) v
  refine ⟨b, hb, hm, hs, (fibre_squares _ _ _ hM).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => charge_one ha hv hb hm i)
    (Nat.cast_nonneg _)

end
end RestrictionMoments
