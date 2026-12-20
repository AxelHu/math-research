import RareLevels.Bridge
import RareLevels.Mixture

/-!
The finite upper bound of Theorem 2, with a binary witness in place of
the binary supremum. Both common-atom assignments in that witness have
cost exactly one. The initial three-test data may have any cost ≤ 1.
-/

noncomputable section
namespace RareLevels.Two.Rows
open TwoIndicators

variable {I : Type*} [Fintype I] {R : Rows I}
variable {p q l ε w v : ℝ}

theorem finite_correction (hpq : p.HolderConjugate q) (h : R.Valid)
    (hs : R.safe q) (hl : 0 < l) (hε : 0 < ε)
    (hw : 0 < w) (hv : 0 < v) (hwv : w+v=1) :
    ∃ A B U V : ℝ, Feasible q A B U V ∧
      (A+U)^q+B^q=1 ∧ A^q+(B+V)^q=1 ∧
      (R.objective p l (ε*w) (ε*v))^p ≤
        (l^(1/p) + (1/p)*l^(1/p-1)*q^(p-1)*(Fintype.card I)*ε)^p +
        ε * (mixture p (w^(1/p)) (v^(1/p)) A B U V)^p := by
  have hδ := div_pos hε hl
  have hα := mul_pos hδ hw
  have hγ := mul_pos hδ hv
  have ht := parameter_open p h hα hγ
  obtain ⟨A,B,U,V,hb,h₁,h₂,h₃⟩ := region_binary hpq hδ hw hv hwv ht
  refine ⟨A,B,U,V,hb,h₁,h₂,?_⟩
  have h₄ := (raw_bound hpq h hα hγ hs).trans (add_le_add_right h₃ _)
  have h₅ := mul_le_mul_of_nonneg_left h₄ hl.le
  rw [mul_add,rescale_quota hpq hl hε hw hv hwv,← mul_assoc l (ε/l),
    mul_div_cancel₀ ε hl.ne'] at h₅
  rw [rescale_power R h hpq hl hε hw hv]
  exact h₅

end RareLevels.Two.Rows
