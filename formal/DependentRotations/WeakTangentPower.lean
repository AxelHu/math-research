import DependentRotations.WeakDirections

/-!
# Realizing every limiting direction to second order by one positive power
-/

noncomputable section
namespace DependentRotations.Mixing

theorem round_direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : ℝ} {X y : V} (ht : 0 < t) (hy : 0 < ‖y‖)
    (hs : ‖y‖ < t^2) (hd : ‖unitDirection y - X‖ < t) :
    ∃ k : ℕ, (k:ℝ) * ‖y‖ ≤ t ∧ ‖(k:ℝ) • y - t • X‖ ≤ 2*t^2 := by
  let k := ⌊t/‖y‖⌋₊
  have hle : (k:ℝ) * ‖y‖ ≤ t := (le_div_iff₀ hy).mp (Nat.floor_le (by positivity))
  have hlt : t < ((k:ℝ)+1) * ‖y‖ := (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one _)
  have he : (k:ℝ) • y - t • X = t • (unitDirection y - X) -
      (t - (k:ℝ) * ‖y‖) • unitDirection y := by
    rw [smul_sub,sub_smul,mul_smul,scale_direction hy]
    abel
  refine ⟨k,hle,?_⟩
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (sub_nonneg.mpr hle),
    unitDirection_norm hy]
  linarith [mul_lt_mul_of_pos_left hd ht]

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup K)

def tangentUnits : Set (E →L[ℝ] E) :=
  limitDirections (fun x : H => displacement ρ x.val)

variable {ρ H} {X : E →L[ℝ] E}

theorem tangent_power (hX : X ∈ tangentUnits ρ H) {t : ℝ} (ht : 0 ≤ t) :
    ∃ a : H, ‖displacement ρ a.val‖ ≤ t ∧
      ‖displacement ρ a.val - t • X‖ ≤ 3*t^2 := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨1,by simp [displacement_one],by simp [displacement_one]⟩
  obtain ⟨y,hy,hs,hd⟩ := hX (min t (t^2)) (by positivity)
  obtain ⟨k,hk,hk'⟩ := round_direction ht hy (lt_min_iff.mp hs).2 (lt_min_iff.mp hd).1
  refine ⟨y^k,(displacement_pow_le ρ y.val k).trans hk,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((k:ℝ) • displacement ρ y.val) _).trans
  have he := (displacement_power_error ρ y.val k).trans
    (pow_le_pow_left₀ (by positivity) hk 2)
  exact (add_le_add he hk').trans (le_of_eq (by ring))

end DependentRotations.Mixing
