import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Stability of real lower and upper limits under a vanishing
additive perturbation. We compare eventual cuts, so the argument also
covers empty or unbounded cuts in a conditionally complete order. -/

noncomputable section
namespace PeakBridge
open Filter Topology

theorem equal_inf_cuts {E : Type*} [ConditionallyCompleteLinearOrder E]
    [NoMaxOrder E] [DenselyOrdered E] {S T : Set E}
    (hs : ∀ x ∈ S, ∀ y, x<y → y∈T) (ht : ∀ x ∈ T, ∀ y, x<y → y∈S) :
    sInf S = sInf T := by
  have hn : S.Nonempty ↔ T.Nonempty := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := exists_gt x
      exact ⟨y,hs x hx y hy⟩
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := exists_gt x
      exact ⟨y,ht x hx y hy⟩
  have hl : lowerBounds S = lowerBounds T := by
    ext z
    constructor
    · intro h x hx
      by_contra! hz
      obtain ⟨y,hxy,hyz⟩ := exists_between hz
      exact hyz.not_ge (h (ht x hx _ hxy))
    · intro h x hx
      by_contra! hz
      obtain ⟨y,hxy,hyz⟩ := exists_between hz
      exact hyz.not_ge (h (hs x hx _ hxy))
  by_cases h : S.Nonempty
  · have hb : BddBelow S ↔ BddBelow T := by unfold BddBelow; rw [hl]
    by_cases hS : BddBelow S
    · apply le_antisymm
      · apply le_csInf (hn.mp h)
        exact (show sInf S ∈ lowerBounds T by rw [← hl]; exact fun _ hx => csInf_le hS hx)
      · apply le_csInf h
        exact (show sInf T ∈ lowerBounds S by rw [hl]; exact fun _ hx => csInf_le (hb.mp hS) hx)
    · rw [csInf_of_not_bddBelow hS,csInf_of_not_bddBelow (hb.not.mp hS)]
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Set.not_nonempty_iff_eq_empty.mp (hn.not.mp h)]

theorem stable_limits {ι : Type*} (L : Filter ι) {f g : ι → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, |f i - g i| < ε) :
    liminf f L=liminf g L ∧ limsup f L=limsup g L := by
  have k (ε : ℝ) (hε : 0<ε) : ∀ᶠ i in L, -ε < f i-g i ∧ f i-g i < ε :=
    (h ε hε).mono (fun _ hi => abs_lt.mp hi)
  constructor
  · change @sInf ℝᵒᵈ _ {x : ℝ | ∀ᶠ i in L, x ≤ f i} =
      @sInf ℝᵒᵈ _ {x : ℝ | ∀ᶠ i in L, x ≤ g i}
    apply equal_inf_cuts (E:=ℝᵒᵈ)
    · intro x hx y hy
      change OrderDual.ofDual y < OrderDual.ofDual x at hy
      filter_upwards [hx,k _ (sub_pos.mpr hy)] with i hi he
      change OrderDual.ofDual x ≤ f i at hi
      change OrderDual.ofDual y ≤ g i
      linarith
    · intro x hx y hy
      change OrderDual.ofDual y < OrderDual.ofDual x at hy
      filter_upwards [hx,k _ (sub_pos.mpr hy)] with i hi he
      change OrderDual.ofDual x ≤ g i at hi
      change OrderDual.ofDual y ≤ f i
      linarith
  · change sInf {x : ℝ | ∀ᶠ i in L, f i ≤ x} = sInf {x : ℝ | ∀ᶠ i in L, g i ≤ x}
    apply equal_inf_cuts
    · intro x hx y hy
      filter_upwards [hx,k _ (sub_pos.mpr hy)] with i hi he
      linarith
    · intro x hx y hy
      filter_upwards [hx,k _ (sub_pos.mpr hy)] with i hi he
      linarith

theorem stable_dimensions {f g : ℝ → ℝ} {C : ℝ}
    (h : ∀ r, 0<r → |f r-g r| ≤ C) :
    let F := fun r => f r/Real.log r⁻¹
    let G := fun r => g r/Real.log r⁻¹
    liminf F (𝓝[>] 0) = liminf G (𝓝[>] 0) ∧ limsup F (𝓝[>] 0) = limsup G (𝓝[>] 0) := by
  have hl : Tendsto (fun r : ℝ=>Real.log r⁻¹) (𝓝[>] 0) atTop := by
    simpa only [Real.log_inv] using tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hc : Tendsto (fun r : ℝ=>C/Real.log r⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hl).const_mul C
  apply stable_limits
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,hl.eventually (eventually_gt_atTop 0),
    hc.eventually_lt_const hε] with r hr hr₀ hsmall
  rw [← sub_div,abs_div,abs_of_pos hr₀]
  exact (div_le_div_of_nonneg_right (h r hr) hr₀.le).trans_lt hsmall

end PeakBridge
