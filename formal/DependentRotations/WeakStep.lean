import DependentRotations.WeakBrackets

/-!
# One correction step with explicit error and length growth
-/

noncomputable section
namespace DependentRotations.Mixing

variable {K α : Type*} [Group K] [DecidableEq α] {H : Subgroup K}
  {v : α → K} {d : K → K → ℝ} {b m q : ℕ} {A δ η ε : ℝ}

theorem InitialNet.correct (hn : InitialNet H v d b m δ) (hd : BracketDistance d)
    (hc : LocalBrackets H d q A η) (hA : 0 ≤ A)
    (hp : 0 < δ) (hu : δ ≤ 1) (hδ : δ ≤ η)
    (hε : (A+q*(4*A+2))*δ*Real.sqrt δ < ε) :
    InitialNet H v d b ((4*q+1)*m) ε := by
  intro g
  obtain ⟨y,hy,hY⟩ := hn g
  have hr : d (g*y⁻¹ : H).val 1 ≤ δ := by
    change d (g.val*y.val⁻¹) 1 ≤ δ
    rw [← hd.right y.val,inv_mul_cancel_right,one_mul,hd.symm]
    exact hy.le
  obtain ⟨l,hl,hs,he⟩ := hc.at_scale hd hA hδ _ hr
  obtain ⟨z,hz,hZ⟩ := hn.brackets hd hp hu l hs
  refine ⟨z*y,?_,(hz.mul hY).mono ?_⟩
  · have heq : d (z*y : H).val g = d z (g*y⁻¹ : H).val := by
      change d (z.val*y.val) g.val = d z.val (g.val*y.val⁻¹)
      rw [← hd.right y.val z.val (g.val*y.val⁻¹),inv_mul_cancel_right]
    rw [heq]
    apply lt_of_le_of_lt _ hε
    apply (hd.triangle _ (bracketProduct l) _).trans
    have hq : (l.length:ℝ) ≤ q := by exact_mod_cast hl
    have hz' := hZ.trans (mul_le_mul_of_nonneg_right hq (by positivity))
    apply (add_le_add hz' he).trans
    exact le_of_eq (by ring)
  · calc
      _ ≤ q * (4*m) + m := Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _
      _ = _ := by ring

end DependentRotations.Mixing
