import IrregularPins.SharpProfiles.Lower

/-! The affine attaining profile when the slope contribution dominates the quota. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {d h q t : ℝ}

def line (t x : ℝ) := t*x

theorem line_profile (P : Parameters d h q t) : Profile d t (line t) where
  zero := mul_zero _
  floor := fun _ _ => le_rfl
  mono := fun _ _ _ _ hxy => mul_le_mul_of_nonneg_left hxy (P.pos.le.trans P.floor)
  slope := by
    intro x y _ hxy _
    unfold line
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right P.cap (sub_nonneg.mpr hxy)

def speed (h t : ℝ) := max (alpha h*t) (t-1)

theorem line_upper (P : Parameters d h q t) (hs : q ≤ alpha h*t) :
    T (line t) d h q ≤ speed h t := by
  let r := speed h t
  have h₁ : alpha h*t ≤ r := le_max_left _ _
  have h₂ : t-1 ≤ r := le_max_right _ _
  have hm : Monotone (fun x => r*x) :=
    fun _ _ hxy => mul_le_mul_of_nonneg_left hxy (P.pos.le.trans (hs.trans h₁))
  suffices T (line t) d h q ≤ r*1-r*0 by simpa using this
  refine T_upper _ _ hm ?_
  intro z hz
  have hab := hz.length.le
  have hcb := hz.anchor.trans hab
  have F := line_profile P
  have hl : M (line t) h q z.c z.b ≤ r*(z.b-z.c) := by
    refine max_le ((L_quota F _ hz.left hcb hz.right).trans
      (mul_le_mul_of_nonneg_right (hs.trans h₁) (sub_nonneg.mpr hcb))) (max_le ?_ ?_)
    · unfold line
      linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hcb)]
    · unfold line
      linarith only [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hcb)]
  have hr : r*(z.a-z.c) ≤ L (line t) (d-1) z.c z.a := by
    apply le_trans _ (M_anchor P F hz.left hz.anchor (hab.trans hz.right))
    unfold M
    apply le_max_of_le_right
    change max (alpha h*t) (t-1)*(z.a-z.c) ≤ _
    rw [max_mul_of_nonneg _ _ (sub_nonneg.mpr hz.anchor)]
    unfold line
    exact max_le_max (by exact le_of_eq (by ring)) (by exact le_of_eq (by ring))
  unfold price
  linarith only [hl,hr]

end SharpProfiles
