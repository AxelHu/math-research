import RotatingProducts.ExteriorConverse.Flags

/-! From unrelated pairwise tests at large gaps to a single nested
family of decomposable tests at every degree. -/

noncomputable section

namespace ExteriorConverse

open RotatingProducts Matrix PivotCharts

def UniformFlag {K : Type*} [NormedField K] {n : ℕ} (A : Square K n) (C L : ℝ) : Prop :=
  ∃ Q : Square K n, Q.det ≠ 0 ∧
    BoundedEntries Q n.factorial ∧ BoundedEntries Q⁻¹ n.factorial ∧
    ∀ k : Fin n, ∃ I : Row n (k.val+1),
      let v := column Q (initial k)
      let u := coeff v 1 I
      u ≠ 0 ∧ Test A (exteriorSize A) L k v u ∧
      ∀ B : Square K n, B.det ≠ 0 →
        Related n C (exteriorSize A) (exteriorSize B) →
        Shared A B (exteriorSize A) (exteriorSize B) C →
        Test B (exteriorSize B) L k v u

/-- This quantifier order allows an arbitrary, even infinite, family
of second matrices. The basis is chosen before the degree, and a
coordinate is selected before all second matrices. -/
theorem upgrade (n : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {K : Type*} [NormedField K] (A : Square K n),
      A.det ≠ 0 → UniformFlag A C L := by
  obtain ⟨D,_,hq⟩ := intrinsic_quotient n C hc
  let D' := max 1 D
  have hd : 1 ≤ D' := le_max_left ..
  have hb : 0 ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
  have hn : 0 ≤ (n : ℝ) * (D' * n.factorial) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (zero_le_one.trans hd) hb)
  refine ⟨flagCost n n.factorial C D', ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (scaleCost_one hn)
        (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (scaleCost_one hb)))) (scaleCost_one hb)
  intro K inst A ha
  obtain ⟨Q,h₁,h₂,h₃,flag⟩ := full_flag hc hd A ha
  refine ⟨Q,h₁,h₂,h₃,?_⟩
  intro k
  obtain ⟨I,hn,hA,hB⟩ := flag k
  refine ⟨I,hn,hA,?_⟩
  intro B hb comp tests
  exact hB B comp fun i j => (hq A B ha hb comp tests i j).trans (le_max_right ..)

end ExteriorConverse
