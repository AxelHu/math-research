import CutOverlaps.QuotientCentred

/-! The three classes together spend at most three quarters.
Every single word can be placed on a list, so the corresponding
prices are strictly positive. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

open Finset

def centredPrice (a d : ℕ) (γ B : ℝ) :=
  Dynamic.price p 2 (credit (a := a) p r norm d γ B)

theorem centred_kraft (hp : p.Positive) (a d : ℕ) (γ B : ℝ)
    (u : Axis K) (z : Space K) :
    (∑ w ∈ univ.filter (compatible s c d u.val z),
      tolerance (centredPrice p r norm a d γ B u w)) ≤ 3/4 := by
  let T := univ.filter (compatible (a := a) s c d u.val z)
  let L (t) := test (a := a) p r norm u d t
  let addOn (t) (w : Word A a) := (if L t w then wordProb p w else 0) / tolerance t / 4
  have pay (t) : ∑ w ∈ T, addOn t w ≤ 1/4 := by
    simp only [addOn]
    rw [←sum_div,←sum_div,←sum_filter]
    exact div_le_div_of_nonneg_right
      ((div_le_one (tolerance_pos _)).mpr (test_mass p r norm u d z a t)) (by norm_num)
  have all : ∑ w ∈ T, wordProb p w ≤ 1 := by
    rw [mass_words]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  calc
    _ ≤ ∑ w ∈ T, (wordProb p w / 4 + addOn (γ*a) w + addOn (B*a) w) := by
      refine sum_le_sum fun w _ => ?_
      unfold centredPrice Dynamic.price basePrice
      rw [priced p hp]
      have n : 0 ≤ wordProb p w := measureReal_nonneg
      have nn (t) : 0 ≤ addOn t w := by
        unfold addOn
        have ps := tolerance_pos t
        split <;> positivity
      change wordProb p w / tolerance
        (if L (B*a) w then B*a else if L (γ*a) w then γ*a else 0) / 4 ≤ _
      have first := nn (γ*a)
      have second := nn (B*a)
      by_cases h : L (B*a) w
      · rw [if_pos h,show addOn (B*a) w = wordProb p w / tolerance (B*a) / 4 by
          simp only [addOn,if_pos h]]
        linarith only [n,first]
      rw [if_neg h]
      by_cases k : L (γ*a) w
      · rw [if_pos k,show addOn (γ*a) w = wordProb p w / tolerance (γ*a) / 4 by
          simp only [addOn,if_pos k]]
        linarith only [n,second]
      rw [if_neg k,show tolerance 0 = 1 by simp [tolerance],div_one]
      linarith only [first,second]
    _ ≤ 3/4 := by
      rw [sum_add_distrib,sum_add_distrib,←sum_div]
      linarith only [all,pay (γ*a),pay (B*a)]

theorem centred_fits (hp : p.Positive) (a d : ℕ) (γ B : ℝ) :
    fits s c d (centredPrice p r norm a d γ B) :=
  fun u z => (centred_kraft p r norm hp a d γ B u z).trans (by norm_num)

theorem centred_positive (hp : p.Positive) (a d : ℕ) (γ B : ℝ)
    (u : Axis K) (w : Word A a) : 0 < centredPrice p r norm a d γ B u w := by
  let z := project u.val (wordCentre s c w)
  let T : Finset (Word A a) := univ.filter (compatible s c d u.val z)
  have mem : w ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,Or.inr ?_⟩
    change (2:ℝ)^d * dist z z ≤ 2*extent K+2
    rw [dist_self,mul_zero]
    have := extent_nn K
    positivity
  have upper := (single_le_sum (f := fun v => tolerance (centredPrice p r norm a d γ B u v))
    (fun _ _ => (tolerance_pos _).le) mem).trans (centred_kraft p r norm hp a d γ B u z)
  by_contra! neg
  have low := tolerance_anti neg
  rw [show tolerance 0 = 1 by simp [tolerance]] at low
  linarith only [low,upper]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem centred_credit_bound {a : ℕ} (d : ℕ) {γ B : ℝ} (nn : 0 ≤ γ) (upper : γ ≤ B)
    (u : Axis K) (w : Word A a) :
    0 ≤ credit p r norm d γ B u w ∧ credit p r norm d γ B u w ≤ B*a := by
  have pB := nn.trans upper
  unfold credit
  split
  · exact ⟨by positivity,le_rfl⟩
  split
  · exact ⟨by positivity,mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg _)⟩
  exact ⟨le_rfl,by positivity⟩

end CutOverlaps.Dictionary.Past.Quotient
