module
public import RankTransport.Derivative

/-!
# Coordinate flips and marginal calibration

The resulting inverse-square tilt is coordinatewise decreasing.
This will ensure that no extra low-error linear rows appear.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {I : Type*} [DecidableEq I]

def toggle (i : I) (x : I → Bool) : I → Bool :=
  Function.update x i (!x i)

lemma toggle_same (i : I) (x : I → Bool) : toggle i x i = !x i :=
  Function.update_self _ _ _

lemma toggle_other (i j : I) (x : I → Bool) (h : j ≠ i) : toggle i x j = x j :=
  Function.update_of_ne h _ _

lemma toggle_twice (i : I) : Function.Involutive (toggle i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j; simp [toggle_same]
  · simp [toggle_other i j _ h]

lemma allowed_toggle (b : I → ℝ) (i : I) (hi : b i ≠ 0) (x : I → Bool) :
    allowed b (toggle i x) ↔ allowed b x := by
  have h (j) (hj : b j = 0) : toggle i x j = x j :=
    toggle_other i j x fun h => hi (h ▸ hj)
  exact ⟨fun a j hj => (h j hj).symm.trans (a j hj),fun a j hj => (h j hj).trans (a j hj)⟩

variable [Fintype I]

lemma toggle_sum (i : I) (F : (I → Bool) → ℝ) :
    (∑ x, F (toggle i x)) = ∑ x, F x :=
  Equiv.sum_comp (Function.Involutive.toPerm (toggle i) (toggle_twice i)) F

lemma toggle_binary (s : I → ℝ) (i : I) (x : I → Bool) :
    ∃ t : ℝ, binary s x = letter (s i) (x i) * t ∧
      binary s (toggle i x) = letter (s i) (!x i) * t := by
  refine ⟨∏ j ∈ univ.erase i, letter (s j) (x j), (mul_prod_erase _ _ (mem_univ i)).symm, ?_⟩
  rw [binary, ← mul_prod_erase _ _ (mem_univ i),toggle_same]
  congr 1
  exact prod_congr rfl fun j hj => by rw [toggle_other _ _ _ (mem_erase.mp hj).1]

lemma toggle_weight (w : I → ℝ) (i : I) (x : I → Bool) :
    weight w x + w i * bit (!x i) = weight w (toggle i x) + w i * bit (x i) := by
  have he : (∑ j ∈ univ.erase i, w j * bit (toggle i x j)) =
      ∑ j ∈ univ.erase i, w j * bit (x j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [toggle_other _ _ _ (mem_erase.mp hj).1]
  unfold weight penalty
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => w j * bit (toggle i x j)) (mem_univ i), he,toggle_same]
  ring

lemma no_tilt_pair (b s w : I → ℝ) (i : I) (hi : b i ≠ 0) (hw : w i = 0)
    (x : I → Bool) :
    raw b s w x * bit (x i) + raw b s w (toggle i x) * bit (toggle i x i) =
      s i * (raw b s w x + raw b s w (toggle i x)) := by
  have he : weight w (toggle i x) = weight w x := by
    simpa [hw] using (toggle_weight w i x).symm
  obtain ⟨t,hx,hy⟩ := toggle_binary s i x
  simp only [raw,restricted,allowed_toggle b i hi,he,toggle_same,hx,hy]
  by_cases ha : allowed b x
  · cases h : x i <;> simp [ha,letter,bit] <;> ring
  simp [ha]

lemma no_tilt_mean (b s w : I → ℝ) (i : I) (hi : b i ≠ 0) (hw : w i = 0) :
    rawMean b s w i = s i * rawTotal b s w := by
  have h := sum_congr (s₁ := univ) rfl (fun x _ => no_tilt_pair b s w i hi hw x)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
    toggle_sum i (fun x => raw b s w x * bit (x i)),toggle_sum i (raw b s w)] at h
  unfold rawMean meanBit rawTotal
  simp only [id_eq]
  linarith

lemma rawMean_zero (b s w : I → ℝ) (i : I) (hi : b i = 0) :
    rawMean b s w i = 0 := by
  unfold rawMean meanBit
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : allowed b x
  · simp [hx i hi,bit]
  · simp [raw,restricted,hx]

lemma calibrated (b s w : I → ℝ) (hb : ∀ i, 0 ≤ b i) (hbs : ∀ i, b i < s i)
    (hs : ∀ i, s i < 1) (hw : 0 ≤ w)
    (hm : ∀ v, 0 ≤ v → objective b s w ≤ objective b s v) (i : I) :
    rawMean b s w i = b i * rawTotal b s w := by
  by_cases hi : b i = 0
  · simp [rawMean_zero b s w i hi,hi]
  have hn := optimum_normalization b s w hw hm
  have hg := optimum_gradient b s w hw hm i
  have hE := expense_pos hb hw
  have hz : 0 < w i := by
    by_contra! h
    have hu := hg.1
    rw [gradient, hn, no_tilt_mean b s w i hi (le_antisymm h (hw i))] at hu
    have hR := raw_pos b s w (fun j => (hb j).trans (hbs j).le) hs
    linarith [mul_pos (mul_pos hE hR) (sub_pos.mpr (hbs i))]
  have hh := hg.2 hz
  rw [gradient,hn] at hh
  apply mul_left_cancel₀ hE.ne'
  linarith

end
end PhasePrices.RankTransport
