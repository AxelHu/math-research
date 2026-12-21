import CutOverlaps.DynamicRebates

/-! The gain and lower tier are chosen before the tolerated error
probability. The zero target needs exactly the zero lower tier. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset

def lowerTier (β γ : ℝ) := 0 ≤ γ ∧ (γ < β ∨ (β = 0 ∧ γ = 0))

theorem slack {β B ρ : ℝ} (nn : 0 ≤ β) (gap : β < B) (pos : 0 < ρ) :
    ∃ γ τ ζ : ℝ, lowerTier β γ ∧ γ ≤ β ∧ 0 < τ ∧ β < ζ ∧ ζ ≤ γ+(B-β)*ρ-β*τ := by
  let e := (B-β)*ρ / 4
  have pe : 0 < e := by unfold e; exact div_pos (mul_pos (sub_pos.mpr gap) pos) (by norm_num)
  let γ := max 0 (β-e)
  let τ := e / (β+1)
  have pt : 0 < τ := by unfold τ; positivity
  have small : γ ≤ β := max_le nn (sub_le_self _ pe.le)
  have cost : β*τ ≤ e := by
    have h : (β+1)*τ = e := mul_div_cancel₀ _ (by positivity)
    linarith only [h,pt]
  refine ⟨γ,τ,β+2*e,⟨le_max_left _ _,?_⟩,small,pt,by linarith only [pe],?_⟩
  · rcases nn.eq_or_lt with z|h
    · exact Or.inr ⟨z.symm,le_antisymm (small.trans z.ge) (le_max_left _ _)⟩
    exact Or.inl (max_lt h (sub_lt_self _ pe))
  have reach : β-e ≤ γ := le_max_right _ _
  have e4 : (B-β)*ρ = 4*e := by unfold e; ring
  linarith only [reach,cost,e4]

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}

def twoTails (β₀ β₁ c ε : ℝ) (b : ι → Word A a → ℝ) :=
  (∀ v w, 0 ≤ b v w) ∧
  (∀ v, p.law.real (prefixEvent (below b β₀ v)) ≤ ε) ∧
  (∀ v, c ≤ p.law.real (prefixEvent (above b β₁ v)))

theorem profitable {β B c : ℝ} (nn : 0 ≤ β) (gap : β < B) (hc : 0 < c) :
    ∃ γ ζ : ℝ, lowerTier β γ ∧ β < ζ ∧
    ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
    ∀ a : ℕ, 0 < a → ∀ b : ι → Word A a → ℝ, twoTails p γ B c ε b →
    ∀ᶠ m : ℕ in atTop, ∀ u : Policy A ι a, p.law.real {x | bill b u m x < ζ*a*m} ≤ η := by
  obtain ⟨ρ,pos,freq⟩ := many_visits (ι := ι) p hc
  obtain ⟨γ,τ,ζ,tier,small,pt,gain,room⟩ := slack nn gap pos
  refine ⟨γ,ζ,tier,gain,?_⟩
  intro η hη
  obtain ⟨ε,pe,rare⟩ := few_visits (ι := ι) p pt (half_pos hη)
  refine ⟨ε,pe,?_⟩
  rintro n live b ⟨nb,lo,hi⟩
  filter_upwards [freq n live _ hi _ (half_pos hη),eventually_gt_atTop 0] with m h pm u
  let X := {x | τ*m < visits (events (below b γ) u) m x}
  let Y := {x | visits (events (above b B) u) m x < ρ*m}
  have inc : {x | bill b u m x < ζ*n*m} ⊆ X ∪ Y := by
    intro x hx
    by_contra h
    obtain ⟨left,right⟩ := not_or.mp h
    exact not_lt.mpr (aggregate b u nb nn small gap room (not_lt.mp left)
      (not_lt.mp right)) hx
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    ((add_le_add (rare n _ lo u m pm) (h u)).trans_eq (add_halves η)))

end CutOverlaps.Dictionary.Past.Dynamic
