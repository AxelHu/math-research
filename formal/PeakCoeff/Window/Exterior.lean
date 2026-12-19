import PeakCoeff.Window.LocalExtension

/-! Quantitative descent until an inverse image lies on the calibrated
arc. Every point in the principal interval is covered, including both
representatives of the antipode. -/

noncomputable section
namespace PeakWindow.Branch
open PeakDigits Real Set

variable {s : ℕ} {δ : ℝ} {V : ℝ → ℝ} (h : Branch s δ V)
include h

theorem repeat_loss : Function.Periodic (loss s δ V) (2*π) := by
  intro z
  have he := h.periodic.nat_mul s ((s:ℝ)*z+π)
  unfold loss level candidate observable
  rw [show (s:ℝ)*(z+2*π)+π=(s:ℝ)*z+π+s*(2*π) by ring,
    he,h.periodic z,show z+2*π+δ=z+δ+2*π by ring,Real.cos_add_two_pi]

variable (hs : 3≤s)
include hs

theorem above {z : ℝ} (hz : contact s<z) (hm : z+δ≤π) : 0<loss s δ V z := by
  have he := edge_pos hs
  obtain ⟨N,hN⟩ := exists_nat_gt ((z-contact s)/(2*edge s))
  have ht : z ≤ contact s + (N:ℝ)*(2*edge s) := by
    linarith only [(div_lt_iff₀ (by positivity : 0<2*edge s)).1 hN]
  clear hN
  induction N generalizing z with
  | zero => simp at ht; exact (hz.not_ge ht).elim
  | succ n ih =>
    push_cast at ht
    apply lt_of_le_of_lt _ (h.right_step hs hz hm)
    rcases le_or_gt (z-2*edge s) (contact s) with hl|hl
    · exact (h.interior_zero ⟨by unfold left; linarith,hl⟩).ge
    · exact (ih hl (by linarith) (by linarith)).le

theorem below {z : ℝ} (hz : z<left s) (hm : -π≤z+δ) : 0<loss s δ V z := by
  have he := edge_pos hs
  obtain ⟨N,hN⟩ := exists_nat_gt ((left s-z)/(2*edge s))
  have ht : left s ≤ z + (N:ℝ)*(2*edge s) := by
    linarith only [(div_lt_iff₀ (by positivity : 0<2*edge s)).1 hN]
  clear hN
  induction N generalizing z with
  | zero => simp at ht; exact (hz.not_ge ht).elim
  | succ n ih =>
    push_cast at ht
    apply lt_of_le_of_lt _ (h.left_step hs hz hm)
    rcases le_or_gt (left s) (z+2*edge s) with hl|hl
    · exact (h.interior_zero ⟨hl,by unfold left at hz; linarith⟩).ge
    · exact (ih hl (by linarith) (by linarith)).le

theorem exterior {z : ℝ} (hz : |z|≤π) (hout : z∉arc s) : 0<loss s δ V z := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  by_cases he : -π≤z+δ ∧ z+δ≤π
  · rcases lt_or_ge z (left s) with hb|hb
    · exact h.below hs hb he.1
    · exact h.above hs (lt_of_not_ge (fun hk => hout ⟨hb,hk⟩)) he.2
  · have hm : π<z+δ := lt_of_not_ge (fun hk => he ⟨by linarith [h.phase.1],hk⟩)
    rw [←h.repeat_loss.sub_eq z]
    exact h.below hs (by linarith [left_bound hs]) (by linarith)

theorem loss_exact {z : ℝ} (hz : |z|≤π) :
    0≤loss s δ V z ∧ (loss s δ V z=0 ↔ z∈arc s) := by
  by_cases hm : z∈arc s
  · exact ⟨(h.interior_zero hm).ge,iff_of_true (h.interior_zero hm) hm⟩
  · have he := h.exterior hs hz hm
    exact ⟨he.le,iff_of_false he.ne' hm⟩

end PeakWindow.Branch
