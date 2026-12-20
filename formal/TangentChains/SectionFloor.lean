import TangentChains.SectionSelection

/-! A ratio obstruction on the cone rules out every positive
lower bound on the normalized section. No normalization is needed
when the section is empty. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {h g : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}
    {R : E → ℝ} {s : Finset ι}

theorem no_lower_of_ratio (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) (hg : ∀ p ∈ K, g p ≤ R p)
    (hu : UnboundedRatio K R h) (s : Finset ι) :
    ¬LowerBound K h (cuts F g s) g := by
  rintro ⟨ε,hε,hb⟩
  obtain ⟨x,hx,hv⟩ := hu ε⁻¹ (inv_pos.mpr hε).le
  have hh : 0 < h x := lt_of_le_of_lt (mul_nonneg (inv_pos.mpr hε).le (hr x hx)) hv
  let y := (h x)⁻¹ • x
  have hy : y ∈ K := hc.scale (inv_pos.mpr hh).le hx
  have h1 : h y = 1 := by unfold y; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hh.ne']
  have ht : ε ≤ (h x)⁻¹ * R x := by
    rcases hb y hy h1 with he|⟨i,he⟩
    · change ε ≤ g ((h x)⁻¹ • x) at he
      rw [map_smul,smul_eq_mul] at he
      exact he.trans (mul_le_mul_of_nonneg_left (hg x hx) (inv_pos.mpr hh).le)
    change ε ≤ g y + (F i y - g y) at he
    rw [add_comm,sub_add_cancel,show y = (h x)⁻¹ • x from rfl,map_smul,smul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left ((hm x hx).1 i) (inv_pos.mpr hh).le)
  rw [le_inv_mul_iff₀ hh,mul_comm] at ht
  exact hv.not_ge ((le_inv_mul_iff₀ hε).mpr ht)

end TangentChains.Sections
