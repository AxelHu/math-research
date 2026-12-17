import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear algebra for the common-permutation lift

Rows can be arbitrary linear readings separating points, not just
coordinate projections.  The flag is useful precisely when a subspace
is not the direct sum of its intersections with the coordinate spaces.
-/

noncomputable section
namespace OrbitImages
open Module Submodule
variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
variable (a : ℕ → V →ₗ[ℝ] E) (U : Submodule ℝ V)

/-- The first j rows are zero. -/
def tailFlag : ℕ → Submodule ℝ V
  | 0 => ⊤
  | j+1 => tailFlag j ⊓ (a j).ker

/-- The jth row lost modulo U when earlier rows are given. -/
def pivot (j : ℕ) : Submodule ℝ E :=
  (U ⊓ tailFlag a j).map (a j)

theorem tailFlag_mem (j : ℕ) (x : V) :
    x ∈ tailFlag a j ↔ ∀ i < j, a i x = 0 := by
  induction j with
  | zero => simp [tailFlag]
  | succ j ih =>
    rw [tailFlag, mem_inf, ih, LinearMap.mem_ker]
    exact ⟨fun h i hi => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | e
      · exact h.2
      · exact h.1 i e, fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),h j (by simp)⟩⟩

lemma factor_reading {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] E) (h : f.ker ≤ g.ker) :
    ∃ u : W →ₗ[ℝ] E, ∀ x, u (f x) = g x := by
  let k := f.ker.liftQ g h
  let q := f.quotKerEquivRange
  obtain ⟨u,hu⟩ := (k.comp q.symm.toLinearMap).exists_extend
  refine ⟨u,fun x => ?_⟩
  have he := LinearMap.congr_fun hu (q (Submodule.Quotient.mk x))
  change u ((q (Submodule.Quotient.mk x) : f.range) : W) =
    k (q.symm (q (Submodule.Quotient.mk x))) at he
  rw [q.symm_apply_apply] at he
  exact he

/-- After the earlier rows have been subtracted, the quotient reading
of row j factors through the original quotient. -/
theorem pivot_recovery (j : ℕ) :
    ∃ u : (V ⧸ U) →ₗ[ℝ] (E ⧸ pivot a U j),
    ∀ x : V, (∀ i < j, a i x = 0) → u (U.mkQ x) = (pivot a U j).mkQ (a j x) := by
  let t := tailFlag a j
  let f := U.mkQ.comp t.subtype
  let g := ((pivot a U j).mkQ.comp (a j)).comp t.subtype
  have h : f.ker ≤ g.ker := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change U.mkQ x.val = 0 at hx
    change (pivot a U j).mkQ (a j x.val) = 0
    rw [mkQ_apply, Quotient.mk_eq_zero] at hx ⊢
    exact mem_map.mpr ⟨x.val,⟨hx,x.property⟩,rfl⟩
  obtain ⟨u,hu⟩ := factor_reading f g h
  exact ⟨u,fun x hx => hu ⟨x,(tailFlag_mem a j x).mpr hx⟩⟩

variable [FiniteDimensional ℝ V]

lemma pivot_step (j : ℕ) :
    finrank ℝ (pivot a U j) + finrank ℝ (U ⊓ tailFlag a (j+1) : Submodule ℝ V) =
      finrank ℝ (U ⊓ tailFlag a j : Submodule ℝ V) := by
  let T := U ⊓ tailFlag a j
  let S := T ⊓ (a j).ker
  have hS : S ≤ T := inf_le_left
  have he := (comapSubtypeEquivOfLe hS).finrank_eq
  rw [show S = T ⊓ (a j).ker from rfl, comap_inf, comap_subtype_self, top_inf_eq] at he
  have h := ((a j).comp T.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,range_subtype,LinearMap.ker_comp, he] at h
  rw [tailFlag, ← inf_assoc]
  exact h

theorem pivot_sum (m : ℕ) (h : ∀ x : V, (∀ i < m, a i x = 0) → x = 0) :
    ∑ j ∈ Finset.range m, finrank ℝ (pivot a U j) = finrank ℝ U := by
  have step (n : ℕ) :
      ∑ j ∈ Finset.range n, finrank ℝ (pivot a U j) +
      finrank ℝ (U ⊓ tailFlag a n : Submodule ℝ V) = finrank ℝ U := by
    induction n with
    | zero => rw [tailFlag,inf_top_eq]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc,pivot_step,ih]
  have ht : tailFlag a m = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun x hx => (Submodule.mem_bot ℝ).mpr (h x ((tailFlag_mem a _ x).mp hx))
  have h0 := step m
  rw [ht,inf_bot_eq] at h0
  simpa using h0

/-- A single row's strict margin pays for the entire error; the test
holds simultaneously in all dimensions and is independent of U. -/
theorem strict_lift [FiniteDimensional ℝ E] (m : ℕ) (h : ∀ x : V, (∀ i < m, a i x = 0) → x = 0)
    (hU : U ≠ ⊥) (row : ℕ → ℝ) (price rate err gap : ℝ)
    (margin : err < gap)
    (lower : ∑ j ∈ Finset.range m, row j - err ≤ price)
    (weak : ∀ j < m, rate ≤ row j + finrank ℝ (pivot a U j))
    (strict : ∀ j < m, pivot a U j ≠ ⊥ →
      rate + gap ≤ row j + finrank ℝ (pivot a U j)) :
    m * rate < price + finrank ℝ U := by
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ Finset.range m, pivot a U j ≠ ⊥ := by
    by_contra! h0
    apply hU
    apply Submodule.finrank_eq_zero.mp
    rw [← pivot_sum a U m h]
    exact Finset.sum_eq_zero fun i hi => Submodule.finrank_eq_zero.mpr (h0 i hi)
  let g := fun i => row i + (finrank ℝ (pivot a U i) : ℝ) - rate
  have hg : gap ≤ ∑ i ∈ Finset.range m, g i :=
    (le_sub_iff_add_le.mpr (by
      rw [add_comm]
      exact strict j (Finset.mem_range.mp hj) hj')).trans
    (Finset.single_le_sum (f:=g)
      (fun i hi => sub_nonneg.mpr (weak i (Finset.mem_range.mp hi))) hj)
  dsimp only [g] at hg
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Nat.cast_sum,
    pivot_sum a U m h,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hg
  linarith

end OrbitImages
