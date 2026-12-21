import CutOverlaps.QuotientLists

/-! Allocate a quarter of the Kraft budget to each of the three
rebate classes. The upper tier wins ties. -/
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
variable {a : ℕ} (hp : p.Positive)

def rebate (d : ℕ) (γ B : ℝ) (u : Axis K) (w : Word A a) :=
  if qualified p r norm u d (B*a) w then B*a
  else if qualified p r norm u d (γ*a) w then γ*a else 0


include hp in
omit [Nonempty A] in
theorem priced (w : Word A a) (t : ℝ) :
    tolerance (bits (wordProb p w) + 2 - t) = wordProb p w / tolerance t / 4 := by
  have pos : 0 < wordProb p w := p.cylinder_pos hp w
  have eq : tolerance (bits (wordProb p w)) = wordProb p w := by
    apply le_antisymm
    · apply (Ball.order (tolerance_pos _) pos).mp
      rw [Angles.bits_tolerance]
    apply (Ball.order pos (tolerance_pos _)).mp
    rw [Angles.bits_tolerance]
  have quarter : tolerance 2 = 1/4 := by
    have h := tolerance_nat 2
    norm_num at h
    exact h
  rw [sub_eq_add_neg,Grid.tolerance_add,Grid.tolerance_add,eq,quarter,
    show tolerance (-t) = (tolerance t)⁻¹ by
      unfold tolerance
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]]
  ring

include hp in
theorem fits_rebate (d : ℕ) (γ B : ℝ) (a : ℕ) :
    fits s c d (Dynamic.price p 2 (rebate (a := a) p r norm d γ B)) := by
  intro u z
  let T := univ.filter (compatible (a := a) s c d u.val z)
  let L (t) := qualified (a := a) p r norm u d t
  let addOn (t) (w : Word A a) := (if L t w then wordProb p w else 0) / tolerance t / 4
  have pay (t) : ∑ w ∈ T, addOn t w ≤ 1/4 := by
    simp only [addOn]
    rw [←sum_div,←sum_div,←sum_filter]
    exact div_le_div_of_nonneg_right
      ((div_le_one (tolerance_pos _)).mpr (list_mass p r norm u d z a t)) (by norm_num)
  have all : ∑ w ∈ T, wordProb p w ≤ 1 := by
    rw [mass_words]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  calc
    _ ≤ ∑ w ∈ T, (wordProb p w / 4 + addOn (γ*a) w + addOn (B*a) w) := by
      refine sum_le_sum fun w _ => ?_
      unfold Dynamic.price basePrice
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
    _ ≤ 1 := by
      rw [sum_add_distrib,sum_add_distrib,←sum_div]
      linarith only [all,pay (γ*a),pay (B*a)]

end CutOverlaps.Dictionary.Past.Quotient
