import IrregularPins.RankDrift

/-! Simultaneous budget for missing labels, instability and all persistence tests. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {Ω I V : Type*} [Fintype Ω] {d J : ℕ}
  (A : Tubes Ω V d) (Q : Law Ω) (f : ℕ → Ω → I) (i : ℕ)
  (lost : ℕ → Ω → Prop) (good : ℕ → Ω → Prop) (Z : Ω → Prop)

def flaw (j : ℕ) (x : Ω) :=
  unequal A Q f i j x ∨ changed A Q f i j x ∨
    parentFail A Q f i lost j x ∨ childFail A Q f i lost j x ∨
      ¬good j x ∨ Z x

theorem combine (J : ℕ) (B C : ℕ → Ω → Prop) :
    Q.tally J (fun j x => B j x ∨ C j x) ≤ Q.tally J B + Q.tally J C := by
  unfold Law.tally
  rw [←sum_add_distrib]
  exact sum_le_sum fun _ _ => Q.mass_or _ _

theorem count_flaw [Fintype I] {u : ℝ} (hu : 0 ≤ u)
    (hn : Nested f (J+A.step i)) (hl : (A.step i:ℝ)*d ≤ u)
    (ha : Q.tally J (unequal A Q f i) ≤ u)
    (ht : J*A.β (i+1) ≤ A.β i*u)
    (hm : Q.tally J lost ≤ A.β (i+1)*u)
    (hs : Q.tally J (fun j x => ¬good j x) ≤ u)
    (hz : J*Q.mass Z ≤ u) :
    Q.tally J (flaw A Q f i lost good Z) ≤ (10+3*(d:ℝ))*u := by
  have hp := le_of_mul_le_mul_left ((parent_charge A Q f i lost J).trans hm) (A.pos _)
  have hc : Q.tally J (childFail A Q f i lost) ≤ 2*u := by
    apply le_of_mul_le_mul_left _ (A.pos i)
    apply (child_charge A Q f i lost J).trans
    linarith only [ht,hm,mul_le_mul_of_nonneg_right (A.dec i) hu]
  have hd := (drift A Q f i lost hn).trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add ha hc)
      (show (0:ℝ) ≤ d+1 by positivity)) hl)
  have hz' : Q.tally J (fun _ => Z) ≤ u := by
    simpa only [Law.tally,sum_const,card_range,nsmul_eq_mul] using hz
  unfold flaw
  refine le_trans (combine Q J _ _) ?_
  refine le_trans (add_le_add ha (combine Q J _ _)) ?_
  refine le_trans (add_le_add le_rfl (add_le_add hd (combine Q J _ _))) ?_
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add hp (combine Q J _ _)))) ?_
  have he := (combine Q J (fun j x => ¬good j x) (fun _ => Z)).trans (add_le_add hs hz')
  linarith only [he,hc]

theorem count_omissions [Fintype I] {u : ℝ} (hu : 0 ≤ u)
    (hn : Nested f (J+A.step i)) (hl : (A.step i:ℝ)*d ≤ u)
    (ha : Q.tally J (unequal A Q f i) ≤ u)
    (hb : A.β i ≤ 1) (ht : J*A.β (i+1) ≤ A.β i*u)
    (hm : Q.tally J lost ≤ A.β (i+1)*u)
    (hs : Q.tally J (fun j x => ¬good j x) ≤ u)
    (hz : J*Q.mass Z ≤ u) :
    (∑ j ∈ range J, omissions Q (inside A Q f i j) (good j)
      (flaw A Q f i lost good Z j)) ≤ (22+6*(d:ℝ))*u := by
  have hw := count_flaw A Q f i lost good Z hu hn hl ha ht hm hs hz
  have h₁ := (near_sum A Q f i J).trans (ht.trans (mul_le_of_le_one_left hu hb))
  unfold Law.tally at hs hw
  unfold miss at h₁
  unfold omissions
  rw [sum_add_distrib,sum_add_distrib,←mul_sum]
  linarith only [h₁,hs,hw]

end IrregularPins.Persist
