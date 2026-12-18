import MultiplicativeConvolutions.FiniteEntropyConditioning

/-! A finite probability coupling matches the common label mass exactly.
The remaining masses live on disjoint label sets. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteMaximumAgreement

open Set
open scoped Classical BigOperators

variable {A : Type*} [Fintype A] (p q : A→ℝ)

def commonMass (a : A) : ℝ := min (p a) (q a)

def leftRemainder (a : A) : ℝ := p a-commonMass p q a
def rightRemainder (a : A) : ℝ := q a-commonMass p q a
def remainderMass : ℝ := ∑ a,leftRemainder p q a

def matchingCoupling (a b : A) : ℝ :=
  (if a=b then commonMass p q a else 0)+leftRemainder p q a*rightRemainder p q b/remainderMass p q

omit [Fintype A] in
theorem leftRemainder_nonneg (a : A) : 0≤leftRemainder p q a :=
  sub_nonneg.mpr (min_le_left _ _)

omit [Fintype A] in
theorem rightRemainder_nonneg (a : A) : 0≤rightRemainder p q a :=
  sub_nonneg.mpr (min_le_right _ _)

theorem remainderMass_nonneg : 0≤remainderMass p q :=
  Finset.sum_nonneg fun a _=>leftRemainder_nonneg p q a

theorem remainders_equal (hp₁ : ∑ a,p a=1) (hq₁ : ∑ a,q a=1) :
    (∑ a,rightRemainder p q a)=remainderMass p q := by
  unfold remainderMass rightRemainder leftRemainder
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hp₁,hq₁]

theorem matchingCoupling_nonneg (hp : ∀ a,0≤p a) (hq : ∀ a,0≤q a) (a b : A) :
    0≤matchingCoupling p q a b := by
  unfold matchingCoupling
  exact add_nonneg (by split; exact le_min (hp a) (hq a); exact le_rfl)
    (div_nonneg (mul_nonneg (leftRemainder_nonneg p q a) (rightRemainder_nonneg p q b)) (remainderMass_nonneg p q))

theorem matchingCoupling_left (hp₁ : ∑ a,p a=1) (hq₁ : ∑ a,q a=1) (a : A) :
    (∑ b,matchingCoupling p q a b)=p a := by
  have ha : (∑ b,(if a=b then commonMass p q a else 0))=commonMass p q a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  unfold matchingCoupling
  rw [Finset.sum_add_distrib,ha]
  have he : (∑ b,leftRemainder p q a*rightRemainder p q b/remainderMass p q)=
      leftRemainder p q a*remainderMass p q/remainderMass p q := by
    simp only [div_eq_mul_inv,←Finset.sum_mul,←Finset.mul_sum,remainders_equal p q hp₁ hq₁]
  rw [he]
  by_cases h : remainderMass p q=0
  · have hA : leftRemainder p q a≤remainderMass p q :=
      Finset.single_le_sum (fun b _=>leftRemainder_nonneg p q b) (Finset.mem_univ a)
    rw [h] at hA
    have hZ := le_antisymm hA (leftRemainder_nonneg p q a)
    simp only [leftRemainder,sub_eq_zero] at hZ
    simp [h,hZ]
  · rw [mul_div_cancel_right₀ _ h]
    unfold leftRemainder
    ring

omit [Fintype A] in
theorem commonMass_flip : commonMass q p=commonMass p q := funext (fun _=>min_comm _ _)

theorem matchingCoupling_flip (hp₁ : ∑ a,p a=1) (hq₁ : ∑ a,q a=1) (a b : A) :
    matchingCoupling q p b a=matchingCoupling p q a b := by
  have hR : remainderMass q p=remainderMass p q := by
    change (∑ a,leftRemainder q p a)=_
    simpa only [leftRemainder,rightRemainder,commonMass_flip p q] using remainders_equal p q hp₁ hq₁
  unfold matchingCoupling
  rw [hR]
  simp only [leftRemainder,rightRemainder,commonMass_flip p q]
  by_cases h : a=b
  · subst b
    ring
  · rw [if_neg (Ne.symm h),if_neg h]
    ring

theorem matchingCoupling_right (hp₁ : ∑ a,p a=1) (hq₁ : ∑ a,q a=1) (b : A) :
    (∑ a,matchingCoupling p q a b)=q b := by
  simp_rw [←matchingCoupling_flip p q hp₁ hq₁]
  exact matchingCoupling_left q p hq₁ hp₁ b

theorem matchingCoupling_diagonal (a : A) : matchingCoupling p q a a=commonMass p q a := by
  unfold matchingCoupling leftRemainder rightRemainder commonMass
  rcases le_total (p a) (q a) with h|h
  · simp [min_eq_left h]
  · simp [min_eq_right h]

theorem matchingCoupling_mismatch (hp₁ : ∑ a,p a=1) (hq₁ : ∑ a,q a=1) :
    (∑ a,∑ b,(if a≠b then matchingCoupling p q a b else 0))=remainderMass p q := by
  have h (a : A) : (∑ b,(if a≠b then matchingCoupling p q a b else 0))=p a-commonMass p q a := by
    rw [show p a-commonMass p q a=(∑ b,matchingCoupling p q a b)-
      matchingCoupling p q a a from by rw [matchingCoupling_left p q hp₁ hq₁,matchingCoupling_diagonal]]
    have hA : (∑ b,if a=b then matchingCoupling p q a b else 0)=matchingCoupling p q a a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        rw [if_neg (Ne.symm hb)]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    rw [←hA,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a=b <;> simp [h]
  simp_rw [h,remainderMass,leftRemainder]

theorem remainderMass_detectingLabels :
    let S := Finset.univ.filter (fun a=>q a≤p a)
    remainderMass p q=(∑ a∈S,p a)-(∑ a∈S,q a) := by
  intro S
  rw [←Finset.sum_sub_distrib]
  unfold remainderMass
  change (∑ a,leftRemainder p q a)=(∑ a∈(Finset.univ.filter (fun a=>q a≤p a)),(p a-q a))
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : q a≤p a
  · simp [leftRemainder,commonMass,h]
  · simp [leftRemainder,commonMass,min_eq_left (le_of_not_ge h),h]

end MultiplicativeConvolutions.FiniteMaximumAgreement
