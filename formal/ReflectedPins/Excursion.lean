import ReflectedPins.ColumnPrice

/-! Finite one-sided weak inequality. The comparison measure may carry arbitrary atoms. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def Starved (S : Finset ℕ) (f : ℕ → ℝ) (b : ℕ) :=
  ∃ l : ℕ, 0 < l ∧ l ≤ b+1 ∧ seg (flag S) (b+1-l) l ≤ seg f (b+1-l) l

variable {S T : Finset ℕ} {f : ℕ → ℝ} {n : ℕ}

theorem flag_unit (S : Finset ℕ) : UnitData (flag S) := by
  intro i
  unfold flag
  split <;> norm_num

theorem flag_mono (h : T ⊆ S) (a l : ℕ) : seg (flag T) a l ≤ seg (flag S) a l := by
  apply sum_le_sum
  intro i _
  by_cases hi : a+i ∈ T
  · simp [flag,hi,h hi]
  · simpa only [flag,if_neg hi] using (flag_unit S (a+i)).1

theorem excursion (h : T ⊆ S) (hn : ∀ i < n, 0 ≤ f i)
    (he : ∀ b ∈ T, Starved S f b) :
    ∀ k ≤ n, seg (flag T) 0 k ≤ seg f 0 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => rw [seg_zero,seg_zero]
    | succ b =>
      by_cases hb : b ∈ T
      · obtain ⟨l,hl,hl',hs⟩ := he b hb
        have hv := ih (b+1-l) (by omega) (by omega)
        have ht := (flag_mono h (b+1-l) l).trans hs
        have hh := add_le_add hv ht
        have hx (g : ℕ → ℝ) : seg g 0 (b+1-l)+seg g (b+1-l) l = seg g 0 (b+1) := by
          simpa only [zero_add,Nat.sub_add_cancel hl'] using (seg_add g 0 (b+1-l) l).symm
        rwa [hx,hx] at hh
      · have hv := ih b (by omega) (by omega)
        have hw : flag T b = 0 := if_neg hb
        unfold seg at hv ⊢
        rw [sum_range_succ,sum_range_succ,zero_add,hw,add_zero]
        exact hv.trans (le_add_of_nonneg_right (hn b hk))

theorem starved_count (h : T ⊆ S) (ht : T ⊆ range n) (hn : ∀ i < n, 0 ≤ f i)
    (he : ∀ b ∈ T, Starved S f b) :
    (T.card:ℝ) ≤ ∑ i ∈ range n, f i := by
  have hv := excursion h hn he n le_rfl
  have hh : (range n).filter (· ∈ T) = T := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun hi => ⟨ht hi,hi⟩⟩
  unfold seg flag at hv
  simp only [zero_add] at hv
  rwa [←sum_filter,hh,sum_const,nsmul_eq_mul,mul_one] at hv

end Shear

end ReflectedPins
