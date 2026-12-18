import MultiplicativeConvolutions.BlockTailScaling

/-! Fixed large blocks absorb all comparison losses while leaving a
strict positive gap for the deviation and the last incomplete block. -/
noncomputable section
namespace MultiplicativeConvolutions.BlockMarginChoice

open MultiplicativeConvolutions.BlockTailScaling

theorem choose_block_margin (u v D L : ℝ) (hu : 0≤u) (huv : u<v) (hvD : v<D)
    (hL : 0≤L) :
    ∃ r η t₀ : ℝ, 0<r ∧ 0<η ∧ 2*r≤t₀ ∧
      ∀ t≥t₀,
        let N := ⌊t/r⌋₊
        0≤t ∧ (N:ℝ)*r≤t ∧ u*t+(N:ℝ)*L≤(r*D-η)*(N:ℝ) := by
  let r := (L+1)/(D-v)
  let η : ℝ := 1
  let t₀ := max (2*r) (r*v/(v-u))
  have hr : 0<r := div_pos (by linarith only [hL]) (sub_pos.mpr hvD)
  have hη : 0<η := zero_lt_one
  have hrEq : r*(D-v)=L+1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hvD.ne')
  have hEq : r*D-η=r*v+L := by dsimp only [η]; linarith only [hrEq]
  refine ⟨r,η,t₀,hr,hη,le_max_left _ _,?_⟩
  intro t ht N
  have ht₀ : 0≤t := hr.le.trans (by
    have := (le_max_left (2*r) (r*v/(v-u))).trans ht
    linarith only [this,hr])
  refine ⟨ht₀,(floor_blocks_depth r t hr ht₀).1,?_⟩
  have hApprox := floor_blocks_target r t u v hr hu huv ((le_max_right _ _).trans ht)
  rw [hEq,add_mul]
  nlinarith only [hApprox]

end MultiplicativeConvolutions.BlockMarginChoice
