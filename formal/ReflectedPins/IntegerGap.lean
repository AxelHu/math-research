import ReflectedPins.Vanishing

/-! Integer affine ranks produce the gap in the transport calculation without a limiting rank assumption. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


variable {n r : ℕ} {p q C E s t : ℝ}

def Rows.Integral (R : Rows n p q E) := ∀ i, ∃ m : ℕ, R.cap i = m

theorem Rows.Integral.gap {R : Rows n p q E} (h : R.Integral) (hc : C ≤ r) :
    R.Gap C r := by
  intro i hi
  obtain ⟨m,hm⟩ := h i
  rw [hm] at hi ⊢
  have hh : (m:ℝ) < r := hi.trans_le hc
  have hw : m+1 ≤ r := Nat.cast_lt.mp hh
  exact le_sub_iff_add_le.mpr (by exact_mod_cast hw)

def Ready (p q s t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (E : ℝ) (R : Rows n p q E),
    E ≤ ε*n ∧ R.Integral ∧ Nonempty (R.Joint s t)

theorem Ready.test (h : Ready p q s t) (hp : 0 < rate p q)
    (ht : p/2 ≤ t) (hr : (r:ℝ) ≤ p) (hc : C ≤ r) (hn : 0 ≤ C)
    (hs : (p-q)*C < rate p q*(p-r+1)) :
    critical (p+1) s t C ≤ 0 := by
  apply limiting (r:=(r:ℝ)) ⟨hp,hn,sub_pos.mpr hs,by linarith only [hr]⟩ ht
  intro ε he
  obtain ⟨n,E,R,hE,hi,T⟩ := h ε he
  exact ⟨n,E,R,hE,hi.gap hc,T⟩

/-- Reach the critical coefficient from below while keeping the chosen
integer fixed. This also handles the equality in the cap C ≤ r. -/
theorem Ready.closed (h : Ready p q s t) (hp : 0 < rate p q)
    (ht : p/2 ≤ t) (hq : q ≤ p) (hr : (r:ℝ) ≤ p) (hc : C ≤ r) (hn : 0 ≤ C)
    (hs : (p-q)*C ≤ rate p q*(p-r+1)) :
    critical (p+1) s t C ≤ 0 := by
  have hw := mul_pos hp (by linarith only [hr] : 0 < p-r+1)
  rcases hn.eq_or_lt with h₀|h₀
  · exact h.test hp ht hr hc hn (by rw [←h₀,mul_zero];exact hw)
  have hsub : Set.Ico (0:ℝ) C ⊆ {z | critical (p+1) s t z ≤ 0} := by
    intro z hz
    apply h.test hp ht hr (hz.2.le.trans hc) hz.1
    rcases hq.eq_or_lt with h'|h'
    · rw [h',sub_self,zero_mul]
      rw [h'] at hw
      exact hw
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hz.2 (sub_pos.mpr h')) hs
  have hcl : IsClosed {z | critical (p+1) s t z ≤ 0} :=
    isClosed_le (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
  have hh := closure_minimal hsub hcl
  rw [closure_Ico h₀.ne] at hh
  exact hh ⟨hn,le_rfl⟩

end ReflectedPins
