import GaussianPins.ExactPins.Powers

/-! A fixed inverse base supports every cardinality in an explicit
interval. The set of exceptional directions is common even across bases. -/
noncomputable section
namespace ExactPins
open GaussianPins GaussianPins.Thin Complex Metric MeasureTheory Measure Set
open scoped NNReal ENNReal

variable {t M : ℕ}

def Admissible (t M : ℕ) := 19≤t ∧ 5^(t+15)≤M ∧ M≤5^(2*(t-19))

theorem interval_fits (h : Admissible t M) :
    Fits (5^(t-2)) (5^(t-19)) M := by
  obtain ⟨ht,hL,hU⟩ := h
  have hw : 4*(H+1)≤5^(t-2) :=
    (by decide : 4*(H+1)≤5^17).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hw,?_,?_,?_⟩
  · refine le_trans (Nat.mul_le_mul_right _ (by decide : scale≤5^17)) ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have he : 5^17*(5:ℕ)^(t-2)≤M := by
      rw [←pow_add,show 17+(t-2)=t+15 by omega]
      exact hL
    rw [count_eq]
    unfold H at hw ⊢
    omega
  · apply hU.trans
    rw [mul_comm 2,pow_mul]
    unfold capacity
    nlinarith

theorem interval_matched (h : Admissible t M) :
    ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=Real.log M/Real.log ((5:ℝ)^t) ∧
      Matched common (baseOf t) M s := by
  have ht := h.1
  have hn := power_norm (t:=t) (by omega)
  have he := consecutive (interval_fits h) hn (base_lattice t) (base_residue (by omega))
  rw [←hn,base_norm] at he
  exact he

theorem common_interval :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ t M : ℕ,
      19≤t → 5^(t+15)≤M → M≤5^(2*(t-19)) →
      ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=Real.log M/Real.log ((5:ℝ)^t) ∧
        Matched G (baseOf t) M s :=
  ⟨common,common_residual.1,common_residual.2,
    fun _ _ ht hl hu => interval_matched ⟨ht,hl,hu⟩⟩

end ExactPins
