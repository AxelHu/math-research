import ReflectedPins.Barrier

/-! Finite intervals and normalized block averages used in the rank-level improvement. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def seg (f : ℕ → ℝ) (a l : ℕ) := ∑ j ∈ range l, f (a+j)
def mean (f : ℕ → ℝ) (a l : ℕ) := seg f a l / (l:ℝ)

def UnitData (f : ℕ → ℝ) := ∀ i, 0 ≤ f i ∧ f i ≤ 1

variable {f g : ℕ → ℝ} {a l k : ℕ}

theorem seg_zero (f : ℕ → ℝ) (a : ℕ) : seg f a 0 = 0 := by simp [seg]

theorem seg_add (f : ℕ → ℝ) (a l k : ℕ) :
    seg f a (l+k) = seg f a l+seg f (a+l) k := by
  unfold seg
  rw [sum_range_add]
  simp only [add_assoc]

theorem seg_split (f : ℕ → ℝ) (a l k : ℕ) :
    (∑ j ∈ range k, seg f (a+j*l) l) = seg f a (k*l) := by
  induction k with
  | zero => simp [seg_zero]
  | succ k ih => rw [sum_range_succ,ih,Nat.succ_mul,seg_add]

theorem seg_upper (a l : ℕ) {x : ℝ} (h : ∀ i, f i ≤ x) : seg f a l ≤ x*l := by
  have hs := sum_le_sum (s:=range l) (fun j _ => h (a+j))
  rwa [sum_const,card_range,nsmul_eq_mul,mul_comm] at hs

theorem seg_nn (hf : UnitData f) (a l : ℕ) : 0 ≤ seg f a l :=
  sum_nonneg fun _ _ => (hf _).1

theorem seg_unit (hf : UnitData f) (a l : ℕ) : seg f a l ≤ l := by
  simpa only [one_mul] using seg_upper (f:=f) a l (fun i => (hf i).2)

theorem seg_shift (hf : UnitData f) (a l k : ℕ) :
    |seg f (a+k) l-seg f a l| ≤ k := by
  have hh : seg f a k+seg f (a+k) l = seg f a l+seg f (a+l) k :=
    (seg_add f a k l).symm.trans ((congrArg (seg f a) (add_comm k l)).trans (seg_add f a l k))
  exact abs_le.mpr ⟨by linarith only [hh,seg_unit hf a k,seg_nn hf (a+l) k],
    by linarith only [hh,seg_unit hf (a+l) k,seg_nn hf a k]⟩

theorem mean_scale (f : ℕ → ℝ) (a : ℕ) {l : ℕ} (hl : 0 < l) :
    mean f a l*l = seg f a l :=
  div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hl))

theorem mean_unit (hf : UnitData f) (a l : ℕ) :
    0 ≤ mean f a l ∧ mean f a l ≤ 1 := by
  refine ⟨div_nonneg (seg_nn hf _ _) (Nat.cast_nonneg _),?_⟩
  rcases Nat.eq_zero_or_pos l with he|he
  · simp [mean,he]
  · exact (div_le_one (Nat.cast_pos.mpr he)).mpr (seg_unit hf _ _)

theorem mean_split (f : ℕ → ℝ) (a : ℕ) (hl : 0 < l) (hk : 0 < k) :
    (∑ j ∈ range k, mean f (a+j*l) l) = mean f a (k*l)*k := by
  apply mul_right_cancel₀ (ne_of_gt (Nat.cast_pos.mpr hl : 0 < (l:ℝ)))
  rw [sum_mul,mul_assoc,←Nat.cast_mul,mean_scale _ _ (Nat.mul_pos hk hl)]
  simp only [mean_scale _ _ hl,seg_split]

end Shear

end ReflectedPins
