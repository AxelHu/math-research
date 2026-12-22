import EntropySubgroups.Information.Gain

/-!
# Conditioning the independent noise on a large event

The gain is mutual information between the input and the sum. Restricting
the noise to an event is different from restricting the input. We use the
restricted likelihood ratio on the event and the constant test one off it.
Their combined reference expectation is at most two. This accounts for
the additive log two in the weighted bound.
-/

noncomputable section

open Finset Real
open EntropyIncrements.Gauss

namespace EntropySubgroups

universe u
variable {Ω : Type u} {Ξ G B : Type*}

namespace Information

/-- Normalize the label weights on a finite restriction. -/
def restricted (w : Ω → ℝ) (s : Finset Ω) (i : ↥s) : ℝ :=
  w i.1 / (∑ j ∈ s, w j)

theorem restricted_pos (w : Ω → ℝ) (s : Finset Ω) (hw : ∀ i, 0 < w i)
    (hm : 0 < ∑ j ∈ s, w j) (i : ↥s) : 0 < restricted w s i :=
  div_pos (hw _) hm

theorem restricted_sum (w : Ω → ℝ) (s : Finset Ω) (hm : 0 < ∑ j ∈ s, w j) :
    (∑ i, restricted w s i) = 1 := by
  unfold restricted
  rw [← sum_div, ← s.sum_subtype (p := fun i => i ∈ s) (fun _ => Iff.rfl) w, div_self hm.ne']

theorem restricted_average (w : Ω → ℝ) (s : Finset Ω) (hm : 0 < ∑ j ∈ s, w j)
    (f : Ω → ℝ) :
    (∑ j ∈ s, w j) * (∑ i : ↥s, restricted w s i * f i.1) = ∑ i ∈ s, w i * f i := by
  rw [mul_sum, s.sum_subtype (p := fun i => i ∈ s) (fun _ => Iff.rfl) (fun i => w i * f i)]
  refine sum_congr rfl fun i _ => ?_
  rw [restricted, ← mul_assoc, mul_div_cancel₀ _ hm.ne']

variable [Fintype Ω] [Fintype Ξ]

/-- This comparison applies to every function, even if the event is not
determined by the function value. -/
theorem restricted_entropy_le (w : Ω → ℝ) (s : Finset Ω) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (hm : 0 < ∑ j ∈ s, w j) (X : Ω → B) :
    (∑ j ∈ s, w j) * discreteEntropy (restricted w s) (fun i : ↥s => X i.1) ≤
      discreteEntropy w X := by
  have hr := discreteEntropy_le_cross (restricted w s) (fun i : ↥s => X i.1) w X
    (restricted_pos w s hw hm) (restricted_sum w s hm) (fun i => (hw i).le) hs
    (fun i => discreteAtom_pos w X hw i.1)
  refine (mul_le_mul_of_nonneg_left hr hm.le).trans ?_
  rw [restricted_average w s hm (fun i => -log (pointMass w X (X i)))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => mul_nonneg (hw i).le
    (neg_nonneg.mpr (log_nonpos (discreteAtom_pos w X hw i).le (discreteAtom_le_one w X hw hs i)))

variable [AddCommGroup G] [DecidableEq G]

/-- An event of positive noise mass can be read from an actual input
and its observed sum. The restricted test is used only on that event. -/
theorem restricted_gain_le (w : Ω → ℝ) (v : Ξ → ℝ) (Y : Ω → G) (W : Ξ → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (hv : ∀ j, 0 < v j) (ht : ∑ j, v j = 1)
    (A : Finset G) (hm : 0 < ∑ j ∈ univ.filter (fun j => W j ∈ A), v j) :
    let s := univ.filter (fun j => W j ∈ A)
    (∑ j ∈ s, v j) * gain w (restricted v s) Y (fun j : ↥s => W j.1) ≤
      gain w v Y W + log 2 := by
  let s := univ.filter (fun j => W j ∈ A)
  let u := restricted v s
  let Z := fun j : ↥s => W j.1
  let F := ratio w u Y Z
  let T := fun i x => if x - Y i ∈ A then F i x else 1
  have hu : ∀ j, 0 < u j := restricted_pos v s hv hm
  have hf : ∀ i x, 0 ≤ F i x := ratio_nonneg w u Y Z hw hu
  have hn (i : Ω) (x : G) : 0 ≤ T i x := by
    unfold T
    split
    · exact hf _ _
    · exact zero_le_one
  have hp (i : Ω) (j : Ξ) : 0 < T i (Y i + W j) := by
    simp only [T, add_sub_cancel_left]
    split
    · next hj =>
        exact ratio_pos w u Y Z hw hu i ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    · exact zero_lt_one
  have hb (x : G) : (∑ i, w i * T i x) ≤ 2 := by
    calc
      _ ≤ ∑ i, w i * (F i x + 1) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le
        unfold T
        split
        · exact le_add_of_nonneg_right zero_le_one
        · exact le_add_of_nonneg_left (hf _ _)
      _ ≤ 2 := by
        simp only [mul_add, mul_one, sum_add_distrib, hs]
        have he : (∑ i, w i * F i x) ≤ 1 := ratio_sum_le w u Y Z x
        linarith only [he]
  have hb' := gain_test w v Y W hw hs hv ht T 2 (by norm_num) hn hp hb
  change (∑ j ∈ s, v j) * gain w u Y Z ≤ _
  refine le_trans (le_of_eq ?_) hb'
  rw [gain_eq_ratio w u Y Z hw hs hu, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm _ (w i)]
  have hr := restricted_average v s hm (fun j => log (F i (Y i + W j)))
  change (∑ j ∈ s, v j) * (∑ j, u j * log (F i (Y i + Z j))) = _ at hr
  rw [hr]
  congr 1
  unfold s
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : W j ∈ A <;> simp [T, hj]

end Information

open Information

/-- On a set carrying at least half the signal mass, the conditional
copy has controlled gain and simultaneously controlled image entropies. -/
theorem condition_half [Fintype Ω] [AddCommGroup G] [DecidableEq G]
    (w : Ω → ℝ) (Y : Ω → G) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (A : Finset G) (hA : (1 : ℝ) / 2 ≤ ∑ i ∈ univ.filter (fun i => Y i ∈ A), w i) :
    ∃ (I : Type u) (_inst : Fintype I) (v : I → ℝ) (W : I → G),
      (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧ (∀ i, W i ∈ A) ∧
      gain w v Y W ≤ 2 * doubling w Y + 2 ∧
      ∀ f : G → AddCircle (1 : ℝ),
        discreteEntropy v (f ∘ W) ≤ 2 * discreteEntropy w (f ∘ Y) := by
  let s := univ.filter (fun i => Y i ∈ A)
  have hm : 0 < ∑ j ∈ s, w j := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hA
  let v := restricted w s
  let W := fun i : ↥s => Y i.1
  have hv : ∀ i, 0 < v i := restricted_pos w s hw hm
  have ht : ∑ i, v i = 1 := restricted_sum w s hm
  refine ⟨↥s, inferInstance, v, W, hv, ht, fun i => (mem_filter.mp i.2).2, ?_, ?_⟩
  · have he : (∑ j ∈ s, w j) * gain w v Y W ≤ doubling w Y + log 2 :=
      restricted_gain_le w w Y Y hw hs hw hs A hm
    have hhalf := (mul_le_mul_of_nonneg_right hA (gain_nonneg w v Y W hw hs hv ht)).trans he
    linarith only [hhalf, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · intro f
    have he : (∑ j ∈ s, w j) * discreteEntropy v (f ∘ W) ≤ discreteEntropy w (f ∘ Y) :=
      restricted_entropy_le w s hw hs hm (f ∘ Y)
    have hhalf := (mul_le_mul_of_nonneg_right hA (discreteEntropy_nonneg v (f ∘ W) hv ht)).trans he
    linarith only [hhalf]

end EntropySubgroups
