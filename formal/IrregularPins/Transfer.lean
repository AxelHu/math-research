import IrregularPins.Codes

/-! Likelihood transfer with an exceptional set measured before the tilt. Negative thresholds are allowed. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω A B : Type*} [Fintype Ω]

structure Transfer (Q P : Law Ω) (E : Ω → Prop) (K R : ℝ) : Prop where
  ac : Q.Dominated P
  support : ∀ x, 0 < Q.w x → E x
  cost : Q.kl P ≤ K
  pos : 0 ≤ R
  bound : ∀ S, Q.mass S ≤ R * P.mass S

/-- The geometric tail estimate and its contribution to the finite error.
The choice of e has no reference to the tilted law. -/
def Tail (P : Law Ω) (E : Ω → Prop) (R H A : ℝ) (p : Ω → ℝ) :=
  ∃ e : ℝ, P.mass (fun x => E x ∧ exp (-A) < p x) ≤ e ∧ R*(max 0 A*e) ≤ H

variable {Q P : Law Ω} {E : Ω → Prop} {K R H L : ℝ}

theorem Transfer.nonneg (D : Transfer Q P E K R) : 0 ≤ K :=
  (Q.kl_nonneg P D.ac).trans D.cost

theorem Tail.nonneg {p : Ω → ℝ} (D : Tail P E R H L p) (hr : 0 ≤ R) : 0 ≤ H := by
  obtain ⟨e,he,hh⟩ := D
  exact (mul_nonneg hr (mul_nonneg (le_max_left _ _) ((P.mass_nonneg _).trans he))).trans hh

theorem Transfer.read [Fintype A] [Fintype B]
    (D : Transfer Q P E K R) (f : Ω → A) (g : Ω → B) {p : Ω → ℝ}
    (h : Tail P E R H L p)
    (hp : ∀ x, 0 < P.w x → E x → (P.fibre f (f x)).massAt g x ≤ p x) :
    L - K - H ≤ givenH Q f g := by
  rcases le_total L 0 with hl|hl
  · linarith only [hl,h.nonneg D.pos,D.nonneg,givenH_ge Q f g]
  obtain ⟨e,he,hh⟩ := h
  rw [max_eq_right hl] at hh
  have ht : P.mass (over P E f (bundle f g) L) ≤ e := by
    apply le_trans _ he
    rw [← Law.ev_indicator,← Law.ev_indicator]
    apply P.ev_mono
    intro x hx
    by_cases hs : over P E f (bundle f g) L x
    · have hb := hs.2
      rw [conditional_atom P f g hx] at hb
      rw [mark,if_pos hs,mark,if_pos ⟨hs.1,hb.trans_le (hp x hx hs.1)⟩]
    · rw [mark,if_neg hs]
      exact mark_nonneg _
  unfold givenH
  linarith only [endpoint Q P D.ac D.support (first_ref f g) hl D.pos D.bound ht,hh,D.cost]

variable {I : Type*} [Fintype I] {J : ℕ} (T : Tilt Ω I J)

theorem of_tilt (h : 0 < T.delta) {B ε : ℝ}
    (hb : 0 < B) (ht : ∀ x, T.A J x ≤ B) (he : 0 < ε)
    (hk : log (B/T.delta) ≤ K) (hr : B/T.delta ≤ R) :
    Transfer (T.law h) T.μ T.E K R := by
  have hn := div_nonneg hb.le h.le
  refine ⟨T.ac h,fun _ hx => T.supported h hx,?_,hn.trans hr,?_⟩
  · have hu := log_pos (show 1 < 1+ε by linarith)
    have hh := sum_nonneg (s:=range J) (fun i _ => (T.law h).mass_nonneg (T.unstable ε i))
    exact (le_add_of_nonneg_right (mul_nonneg hu.le hh)).trans ((T.budget h ht he).trans hk)
  · exact fun S => (T.mass_control h ht S).trans
      (mul_le_mul_of_nonneg_right hr (T.μ.mass_nonneg _))

end IrregularPins
