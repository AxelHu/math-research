import DependentRotations.WeakCoordinateLift

/-!
# Error control for multiplying two first-order lifts
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}

theorem append_brackets (l m : List (H × H)) :
    bracketProduct (l ++ m) = bracketProduct l * bracketProduct m := by
  simp only [bracketProduct,List.map_append,List.prod_append]

theorem displacement_mul_le (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (x y : K) :
    ‖displacement ρ (x*y)‖ ≤ ‖displacement ρ x‖ + ‖displacement ρ y‖ := by
  simpa only [one_mul,displacement_norm] using (rotation_bracket_distance ρ).mul_le x 1 y 1

theorem product_linear_error {x y : K} {U V : E →L[ℝ] E} {A B t : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ t) (hs : t ≤ 1)
    (hx : ‖displacement ρ x‖ ≤ A*t) (hy : ‖displacement ρ y‖ ≤ B*t)
    (he : ‖displacement ρ x - U‖ ≤ A*t*Real.sqrt t)
    (hf : ‖displacement ρ y - V‖ ≤ B*t*Real.sqrt t) :
    ‖displacement ρ (x*y) - (U+V)‖ ≤ (A+B+A*B)*t*Real.sqrt t := by
  have hh : displacement ρ (x*y) - (U+V) =
      (displacement ρ x-U) + (displacement ρ y-V) + displacement ρ x * displacement ρ y := by
    rw [displacement_mul]
    abel
  have hsq : t ≤ Real.sqrt t := by
    nlinarith [Real.sq_sqrt ht,Real.sqrt_nonneg t]
  have hp : ‖displacement ρ x * displacement ρ y‖ ≤ A*t*(B*Real.sqrt t) :=
    (norm_mul_le _ _).trans (mul_le_mul hx (hy.trans (mul_le_mul_of_nonneg_left hsq hb))
      (norm_nonneg _) (mul_nonneg ha ht))
  rw [hh]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add he hf)) hp).trans
  exact le_of_eq (by ring)

theorem smallFactors.mono {d : K → K → ℝ} {l : List (H × H)} {r s : ℝ}
    (hl : smallFactors d l r) (hrs : r ≤ s) : smallFactors d l s :=
  fun p h => ⟨(hl p h).1.trans hrs,(hl p h).2.trans hrs⟩

theorem smallFactors.append {d : K → K → ℝ} {l m : List (H × H)} {r : ℝ}
    (hl : smallFactors d l r) (hm : smallFactors d m r) : smallFactors d (l ++ m) r :=
  fun p h => (List.mem_append.mp h).elim (hl p) (hm p)

end DependentRotations.Mixing
