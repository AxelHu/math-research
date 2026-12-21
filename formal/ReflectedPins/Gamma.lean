import ReflectedPins.IntegerGap

/-! The finite maximum of the integer rank gains, with its saturation at q = p. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def reward (p q r : ℝ) := if p = q then r else min r (rate p q*(p-r+1)/(p-q))

/-- The extra candidate r = 0 has value zero throughout the admissible
region and is harmless. It allows an unconditional definition. -/
def gamma (p : ℕ) (q : ℝ) :=
  (range (p+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero p)) (fun r => reward p q r)

variable {p r : ℕ} {s t q C : ℝ}

theorem attained (p : ℕ) (q : ℝ) :
    ∃ r : ℕ, r ≤ p ∧ gamma p q = reward p q r := by
  obtain ⟨r,hr,he⟩ := exists_mem_eq_sup' (s:=range (p+1))
    (nonempty_range_iff.mpr (Nat.succ_ne_zero p)) (fun i => reward p q i)
  exact ⟨r,Nat.le_of_lt_succ (mem_range.mp hr),he⟩

theorem gamma_le (p : ℕ) (q : ℝ) : gamma p q ≤ p := by
  obtain ⟨r,hr,he⟩ := attained p q
  rw [he,reward]
  split
  · exact Nat.cast_le.mpr hr
  · exact (min_le_left _ _).trans (Nat.cast_le.mpr hr)

theorem get_reward (hr : r ≤ p) (hc : C ≤ r) (hp : q ≤ p)
    (h : (p-q)*C ≤ rate p q*(p-r+1)) : C ≤ gamma p q := by
  have hh : reward p q r ≤ gamma p q := le_sup' (fun i : ℕ => reward p q i)
    (mem_range.mpr (Nat.lt_succ_of_le hr))
  apply le_trans _ hh
  unfold reward
  split
  · exact hc
  · rename_i he
    exact le_min hc ((le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm he)))).mpr
      (by rw [mul_comm]; exact h))

theorem gamma_at_full (p : ℕ) : gamma p p = p := by
  apply le_antisymm (gamma_le _ _)
  apply get_reward (r:=p) le_rfl le_rfl le_rfl
  unfold rate
  linarith only [Nat.cast_nonneg (α:=ℝ) p]

theorem gamma_bound (hq : q ≤ p) (h : 0 < rate p q) :
    p*rate p q/q ≤ gamma p q := by
  have hq' : 0 < q := by unfold rate at h;linarith only [h,hq]
  let v := p*rate p q/q
  have h₁ : 0 ≤ v := div_nonneg (mul_nonneg (Nat.cast_nonneg _) h.le) hq'.le
  have h₂ : v ≤ p := by
    apply (div_le_iff₀ hq').mpr
    exact mul_le_mul_of_nonneg_left (by unfold rate;linarith only [hq]) (Nat.cast_nonneg _)
  have he : q*v = p*rate p q := by unfold v;field_simp
  apply get_reward (Nat.ceil_le.mpr h₂) (Nat.le_ceil v) hq
  have hh := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one h₁) h
  unfold rate at *
  linarith only [he,hh]

theorem integer_threshold (P : Ready p q s t) (ht : (p:ℝ)/2 ≤ t)
    (hq : q ≤ p) (h : 0 < rate p q) :
    critical (p+1) s t (gamma p q) ≤ 0 := by
  obtain ⟨r,hr,he⟩ := attained p q
  have hr' : (r:ℝ) ≤ p := Nat.cast_le.mpr hr
  have hh := mul_pos h (by linarith only [hr'] : 0 < (p:ℝ)-r+1)
  rw [he,reward]
  split
  · rename_i hp
    apply P.closed h ht hq hr' le_rfl (Nat.cast_nonneg _)
    rw [←hp,sub_self,zero_mul]
    rw [←hp] at hh
    exact hh.le
  · rename_i hp
    have hd := sub_pos.mpr (lt_of_le_of_ne hq (Ne.symm hp))
    apply P.closed h ht hq hr' (min_le_left _ _)
      (le_min (Nat.cast_nonneg _) (div_nonneg hh.le hd.le))
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp (min_le_right _ _)

end ReflectedPins
