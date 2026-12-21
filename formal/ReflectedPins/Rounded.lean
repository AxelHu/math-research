import ReflectedPins.OpenTest

/-! The new coefficient, including its integer floor and the endpoint q = p. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def bonus (q : ℝ) := 2*((⌈q⌉₊:ℝ)-q)
def gamma0 (p q : ℝ) := 2*(⌈q⌉₊:ℝ)-p
def raised (p q r : ℝ) := if p = q then r else min r (bonus q + rate p q*(p-r+1)/(p-q))

def roundedGamma (p : ℕ) (q : ℝ) :=
  (range (p+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero p)) (fun i => raised p q i)

variable {p r : ℕ} {q C : ℝ}

theorem bonus_pos (q : ℝ) : 0 ≤ bonus q :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.le_ceil q))

theorem baseline_eq (p q : ℝ) : gamma0 p q = rate p q+bonus q := by
  unfold gamma0 rate bonus
  ring

theorem raised_witness (p : ℕ) (q : ℝ) :
    ∃ r : ℕ, r ≤ p ∧ roundedGamma p q = raised p q r := by
  obtain ⟨r,hr,h⟩ := exists_mem_eq_sup' (s:=range (p+1))
    (nonempty_range_iff.mpr (Nat.succ_ne_zero p)) (fun i => raised p q i)
  exact ⟨r,Nat.le_of_lt_succ (mem_range.mp hr),h⟩

theorem rounded_ceiling (p : ℕ) (q : ℝ) : roundedGamma p q ≤ p := by
  obtain ⟨r,hr,h⟩ := raised_witness p q
  rw [h,raised]
  split
  · exact Nat.cast_le.mpr hr
  · exact (min_le_left _ _).trans (Nat.cast_le.mpr hr)

theorem raises (p : ℕ) (q : ℝ) : gamma p q ≤ roundedGamma p q := by
  obtain ⟨r,hr,h⟩ := attained p q
  have hh : raised p q r ≤ roundedGamma p q := le_sup' (fun i : ℕ => raised p q i)
    (mem_range.mpr (Nat.lt_succ_of_le hr))
  apply le_trans _ hh
  rw [h,reward,raised]
  split
  · exact le_rfl
  · exact min_le_min le_rfl (le_add_of_nonneg_left (bonus_pos q))

theorem rounded_full (p : ℕ) : roundedGamma p p = p :=
  le_antisymm (rounded_ceiling _ _) ((gamma_at_full p).ge.trans (raises p p))

theorem get_raised (hr : r ≤ p) (hc : C ≤ r) (hp : q ≤ p)
    (h : (p-q)*(C-bonus q) ≤ rate p q*(p-r+1)) :
    C ≤ roundedGamma p q := by
  have hh : raised p q r ≤ roundedGamma p q := le_sup' (fun i : ℕ => raised p q i)
    (mem_range.mpr (Nat.lt_succ_of_le hr))
  apply le_trans _ hh
  unfold raised
  split
  · exact hc
  · rename_i he
    refine le_min hc ?_
    rw [add_comm,←sub_le_iff_le_add]
    exact (le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm he)))).mpr
      (by rw [mul_comm];exact h)

theorem integer_floor (hq : q ≤ p) (hp : 0 < rate p q) :
    gamma0 p q ≤ roundedGamma p q := by
  have hh : ⌈q⌉₊ ≤ p := Nat.ceil_le.mpr hq
  have hv : p ≤ 2*⌈q⌉₊ := by
    have hu : (p:ℝ) ≤ 2*(⌈q⌉₊:ℝ) := by
      unfold rate at hp
      linarith only [hp,Nat.le_ceil q]
    exact_mod_cast hu
  let r := 2*⌈q⌉₊-p
  have hr : r ≤ p := by unfold r;omega
  have he : (r:ℝ) = gamma0 p q := by
    unfold r gamma0
    rw [Nat.cast_sub hv,Nat.cast_mul,Nat.cast_ofNat]
  apply get_raised hr he.ge hq
  have hq' : 0 < q := by unfold rate at hp;linarith only [hp,hq]
  have hu : (r:ℝ) ≤ q+1 := (Nat.cast_le.mpr (show r ≤ ⌈q⌉₊ by unfold r;omega)).trans
    (Nat.ceil_lt_add_one hq'.le).le
  rw [baseline_eq,add_sub_cancel_right,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu]) hp.le

theorem rounded_candidate (hq : q ≤ p) (hp : 0 < rate p q) :
    ∃ r : ℕ, (r:ℝ) ≤ p ∧ roundedGamma p q ≤ r ∧ bonus q < roundedGamma p q ∧
      (p-q)*(roundedGamma p q-bonus q) ≤ rate p q*(p-r+1) := by
  obtain ⟨r,hr,he⟩ := raised_witness p q
  have hr' : (r:ℝ) ≤ p := Nat.cast_le.mpr hr
  have hh := mul_pos hp (by linarith only [hr'] : 0 < (p:ℝ)-r+1)
  have hg : bonus q < roundedGamma p q := by
    linarith only [hp,integer_floor hq hp,baseline_eq (p:ℝ) q]
  refine ⟨r,hr',?_,hg,?_⟩
  · rw [he,raised]
    split
    · exact le_rfl
    · exact min_le_left _ _
  · rcases hq.eq_or_lt with hw|hw
    · rw [hw,sub_self,zero_mul]
      rw [hw] at hh
      exact hh.le
    rw [he,raised,if_neg hw.ne',mul_comm]
    apply (le_div_iff₀ (sub_pos.mpr hw)).mp
    rw [sub_le_iff_le_add,add_comm]
    exact min_le_right _ _

end ReflectedPins
