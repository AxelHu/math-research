import RPSecant

/-! # Packing threshold crossings by a single cap loss and the increase on the low side -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase


/-- Disjoint forward intervals in an ordered sample, including equality at an endpoint. -/
lemma interval_budget {u f : ℝ → ℝ} {r : ℝ} (hm : Monotone u)
    {a b : ℝ} (S : Finset ℝ)
    (hab : a ≤ b+r) (hl : ∀ t ∈ S, a ≤ t) (hu : ∀ t ∈ S, t ≤ b)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x < y → x+r ≤ y)
    (hf : ∀ x ≤ b, f x ≤ u (x+r)-u x) :
    ∑ x ∈ S, f x ≤ u (b+r) - u a := by
  induction S using Finset.induction_on_min generalizing a with
  | empty => rw [Finset.sum_empty]; exact sub_nonneg.mpr (hm hab)
  | insert x S hmin ih =>
    have hnx : x ∉ S := fun h ↦ (lt_irrefl _) (hmin _ h)
    have hax := hl x (Finset.mem_insert_self ..)
    have hxb := hu x (Finset.mem_insert_self ..)
    have hg : ∀ y ∈ S, x+r ≤ y := fun y hy ↦
      hs x (Finset.mem_insert_self ..) y (Finset.mem_insert_of_mem hy) (hmin _ hy)
    have ht := ih (a := x+r) (by linarith only [hxb]) hg
      (fun y hy ↦ hu y (Finset.mem_insert_of_mem hy))
      (fun z hz y hy ↦ hs z (Finset.mem_insert_of_mem hz) y (Finset.mem_insert_of_mem hy))
    rw [Finset.sum_insert hnx]
    linarith only [ht,hf x hxb,hm hax]

variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ}
variable {h : ℝ} {C H B : ℝ → ℝ}

lemma charge_step (d : Data p m h C H B) {t b r : ℝ}
    (hb : t ≤ b) (hr : 0 < r) :
    exp (-b)*(1-exp (-r))*gap p m h B t ≤
        (exp (-b)*(1-exp (-r))*B (t+r) - densityLoss p m h C (t+r)) -
        (exp (-b)*(1-exp (-r))*B t - densityLoss p m h C t) := by
  have hl : 0 < 1-exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hr))
  rcases le_total (gap p m h B t) (B (t+r)-B t) with he|he
  · have hmono := loss_decreasing d (le_add_of_nonneg_right hr.le : t ≤ t+r)
    have hu := mul_le_mul_of_nonneg_left he (mul_pos (exp_pos (-b)) hl).le
    linarith only [hu,hmono]
  have hn := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hb)) hl.le)
      (sub_nonneg.mpr he)
  linarith only [hn,tilted_budget d t hr.le]

/-- A packing inequality for the true loss on strict threshold crossings.
Only the variation of the parent's low truncation is paid. -/
theorem packing (d : Data p m h C H B) {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (S : Finset ℝ) (hl : ∀ t ∈ S, a ≤ t) (hu : ∀ t ∈ S, t ≤ b)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x < y → x+r ≤ y) :
    ∑ x ∈ S, gap p m h B x ≤
      B (b+r)-B a + exp (b-a)/(1-exp (-r))*gap p m h C a := by
  let z := exp (-b)*(1-exp (-r))
  have hh : 0 < 1-exp (-r) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hr))
  have hz : 0 < z := mul_pos (exp_pos _) hh
  let u := fun x ↦ z*B x - densityLoss p m h C x
  have hm : Monotone u := fun _ _ he ↦ sub_le_sub
    (mul_le_mul_of_nonneg_left (d.small.mono he) hz.le) (loss_decreasing d he)
  have hx := interval_budget (f := fun t ↦ z*gap p m h B t) hm S
    (show a ≤ b+r by linarith) hl hu hs (fun _ ht ↦ charge_step d ht hr)
  rw [← Finset.mul_sum] at hx
  have he : z*(exp (b-a)/(1-exp (-r))*gap p m h C a) = densityLoss p m h C a := by
    have hi : exp (-b)*exp (b-a)=exp (-a) := by rw [← exp_add]; congr 1; ring
    unfold densityLoss z
    rw [← hi]
    field_simp
  have h0 : 0 ≤ densityLoss p m h C (b+r) :=
    mul_nonneg (exp_pos _).le (sub_nonneg.mpr (d.cap.below _))
  apply le_of_mul_le_mul_left _ hz
  rw [mul_add,he]
  unfold u at hx
  linarith only [hx,h0]

theorem packing_count (d : Data p m h C H B) {a b r ε : ℝ}
    (hab : a ≤ b) (hr : 0 < r) (S : Finset ℝ)
    (hl : ∀ t ∈ S, a ≤ t) (hu : ∀ t ∈ S, t ≤ b)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x < y → x+r ≤ y)
    (he : ∀ t ∈ S, ε ≤ gap p m h B t) :
    S.card * ε ≤ B (b+r)-B a + exp (b-a)/(1-exp (-r))*gap p m h C a := by
  have hq : ∑ _x ∈ S, ε ≤ ∑ t ∈ S, gap p m h B t := Finset.sum_le_sum he
  rw [Finset.sum_const,nsmul_eq_mul] at hq
  exact hq.trans (packing d hab hr S hl hu hs)

end LatticeRead.RightPhase
end
