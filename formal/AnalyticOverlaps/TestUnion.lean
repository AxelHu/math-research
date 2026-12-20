import AnalyticOverlaps.InformationTree

/-! From individual accept/reject tests at a split to one joint test.
There is no independence requirement between the different tests. -/

noncomputable section
namespace AnalyticOverlaps.Test
open Finset

variable {X Y : Type*} [Fintype Y]

omit [Fintype Y] in
lemma table_sum (w : X → Y → ℝ) (E : Finset Y) (S : Finset X) :
    ∑ y ∈ E, table w S y = ∑ x ∈ S, ∑ y ∈ E, w x y := by
  simp only [table, sum_apply]
  rw [sum_comm]

lemma table_mass (w : X → Y → ℝ) (S : Finset X) :
    mass (table w S) = ∑ x ∈ S, mass (w x) :=
  table_sum w univ S

omit [Fintype Y] in
lemma union_bound (v : Y → ℝ) (hv : ∀ y, 0 ≤ v y)
    (S : Finset X) (E : X → Finset Y) [DecidableEq Y] :
    ∑ y ∈ S.biUnion E, v y ≤ ∑ x ∈ S, ∑ y ∈ E x, v y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [biUnion_insert, sum_insert ha]
      have hn := sum_nonneg (s := E a ∩ S.biUnion E)
        (f := v) (fun i _ => hv i)
      linarith [sum_union_inter (s₁ := E a) (s₂ := S.biUnion E) (f := v)]

/-- No dependence on how thin the parent cell is. The assumptions on the
rates are exactly those needed to make the union bound affordable. -/
theorem detects_of_individual {w : X → Y → ℝ} (hw : ∀ x y, 0 ≤ w x y)
    {β δ : ℝ} {S T : Finset X} (E : X → Finset Y)
    (ha : 0 < mass (table w S)) (hab : mass (table w S) ≤ mass (table w T))
    (hit : ∀ x ∈ S, β * mass (w x) ≤ ∑ y ∈ E x, w x y)
    (miss : ∀ x ∈ S, ∀ z ∈ T, ∑ y ∈ E x, w z y ≤ δ * mass (w z))
    (hsmall : (S.card : ℝ) * δ ≤ β / 2)
    (hrare : (S.card : ℝ) * δ * mass (table w T) ≤ mass (table w S)) :
    Detects β (table w S) (table w T) := by
  classical
  have h2 : ∑ y ∈ S.biUnion E, table w T y ≤
      (S.card : ℝ) * δ * mass (table w T) := by
    calc
      _ ≤ ∑ x ∈ S, ∑ y ∈ E x, table w T y :=
        union_bound _ (table_nonneg w hw T) S E
      _ ≤ ∑ _ ∈ S, δ * mass (table w T) := by
        apply sum_le_sum
        intro x hx
        rw [table_sum, table_mass, mul_sum]
        exact sum_le_sum (miss x hx)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]
  refine ⟨ha, hab, S.biUnion E, ?_, ?_, h2.trans hrare⟩
  · rw [table_mass, mul_sum, table_sum]
    refine sum_le_sum fun x hx => (hit x hx).trans ?_
    exact sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_biUnion.mpr ⟨x, hx, hy⟩) (fun y _ _ => hw x y)
  · have hb := (ha.trans_le hab).le
    linarith [mul_le_mul_of_nonneg_right hsmall hb]

end AnalyticOverlaps.Test
