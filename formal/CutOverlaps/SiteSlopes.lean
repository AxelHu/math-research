import CutOverlaps.SiteProposal

/-! The angular scale can be made arbitrarily small compared
with the spelling length. The bridge length and all constants
remain fixed while the spelling length tends to infinity. -/

noncomputable section
namespace CutOverlaps.Guarded
open Components Angles Phase TestGeometry

theorem slopes {χ a b t D d₀ : ℝ} (e : Exponents D d₀) (T B : ℕ)
    (lt : χ < a) (gap : a < b) (pos : 0 < χ) (pt : 0 < t) :
    ∃ w δ γ : ℝ, 0 < w ∧ χ+w*(χ+1) < b ∧ 0 < δ ∧ T*δ < w ∧
      ((B+2:ℕ):ℝ)*δ < (b-a)/2 ∧ 0 < γ ∧ γ < 1 ∧ γ < t*δ ∧ γ ≤ e.margin*δ := by
  have diff := sub_pos.mpr (lt.trans gap)
  obtain ⟨w,pw,range⟩ := exists_between (div_pos diff
    (show 0 < χ+1 by positivity))
  have room := (lt_div_iff₀ (by positivity)).mp range
  have high := half_pos (sub_pos.mpr gap)
  obtain ⟨δ,pd,size⟩ := exists_between (lt_min (div_pos pw
    (show 0 < (T:ℝ)+1 by positivity)) (div_pos high
    (show 0 < ((B+2:ℕ):ℝ) by positivity)))
  obtain ⟨len,time⟩ := lt_min_iff.mp size
  obtain ⟨γ,pg,low⟩ := exists_between (lt_min zero_lt_one
    (lt_min (mul_pos pt pd) (mul_pos e.margin_pos pd)))
  obtain ⟨short,both⟩ := lt_min_iff.mp low
  obtain ⟨tiny,slack⟩ := lt_min_iff.mp both
  refine ⟨w,δ,γ,pw,by linarith only [room],pd,?_,?_,pg,short,tiny,slack.le⟩
  · linarith only [(lt_div_iff₀ (by positivity)).mp len,pd]
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp time

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {I : Set 𝕜}

theorem constants (d : Distortion.Data g I) {M : ℝ} (big : 1 ≤ M) :
    ∃ C : ℝ, M ≤ C ∧ Constants d C := by
  let C := max (max (outerCost d) (wholeCost d)) (max M (max (d.maximum*wholeCost d) d.loss))
  have a : max (outerCost d) (wholeCost d) ≤ C := le_max_left _ _
  have b : max M (max (d.maximum*wholeCost d) d.loss) ≤ C := le_max_right _ _
  have m : M ≤ C := (le_max_left _ _).trans b
  have c : max (d.maximum*wholeCost d) d.loss ≤ C := (le_max_right _ _).trans b
  exact ⟨C,m,⟨big.trans m,(le_max_left _ _).trans a,(le_max_right _ _).trans a,
    (le_max_left _ _).trans c,(le_max_right _ _).trans c⟩⟩

end CutOverlaps.Guarded
