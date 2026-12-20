import PlaneGap.Branch

/-! Replace selected information on an event by a multiplicative charge on
its occupied parent cells, with an exact factor one for skipped steps. -/

noncomputable section

namespace PlaneGap.Law

open Finset Real

variable {A B : Type*} [Fintype A] [DecidableEq B]
  (P : Law A) (F : View A B) (hp : ∀ x, 0 < P.p x)

include hp in
theorem parent_cost (j : ℕ) (T : Finset A) (f : A → ℝ) (hf : F.reads j f)
    (u : B) (c : ℕ) (hc : (F.children T j u).card ≤ c) :
    (∑ x ∈ F.localSet T j u, P.p x *
      exp (f x + (P.info F (j+1) x - P.info F j x))) ≤
    c * ∑ x ∈ F.localSet (F.cover T j) j u, P.p x * exp (f x) := by
  by_cases h : F.localSet T j u = ∅
  · rw [h,sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun x _ =>
      mul_nonneg (P.nonneg x) (exp_pos _).le)
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h
  have hua := (mem_filter.mp ha).2
  have hpos := P.cell_at_pos F hp j a
  rw [hua] at hpos
  have hh : F.localSet (F.cover T j) j u = F.localSet univ j u := by
    ext x
    simp only [View.localSet, mem_filter, mem_univ, true_and]
    exact ⟨fun he => he.2, fun he =>
      ⟨(F.mem_cover T j x).mpr ⟨a,(mem_filter.mp ha).1,hua.trans he.symm⟩,he⟩⟩
  have he : (∑ x ∈ F.localSet (F.cover T j) j u, P.p x * exp (f x)) =
      P.cell F j u * exp (f a) := by
    rw [hh,cell,sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [hf ((mem_filter.mp hx).2.trans hua.symm)]
  rw [he]
  calc
    _ = (∑ x ∈ F.localSet T j u, P.p x * exp (P.info F (j+1) x)) *
        (P.cell F j u * exp (f a)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      have hu := (mem_filter.mp hx).2
      have hi : P.info F j x = -log (P.cell F j u) := by rw [info,hu]
      rw [hi,hf (hu.trans hua.symm),sub_neg_eq_add, exp_add, exp_add, exp_log hpos]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((P.local_cost F hp j T u).trans (Nat.cast_le.mpr hc))
      (mul_nonneg hpos.le (exp_pos _).le)

variable [Fintype B]

include hp in
theorem selected_cost (j : ℕ) (T : Finset A) (f : A → ℝ) (hf : F.reads j f)
    (c : ℕ) (hc : ∀ u, (F.children T j u).card ≤ c) :
    (∑ x ∈ T, P.p x * exp (f x + (P.info F (j+1) x - P.info F j x))) ≤
      c * ∑ x ∈ F.cover T j, P.p x * exp (f x) := by
  rw [← sum_fiberwise T (F.obs j), ← sum_fiberwise (F.cover T j) (F.obs j),mul_sum]
  exact sum_le_sum fun u _ => P.parent_cost F hp j T f hf u c (hc u)

end PlaneGap.Law
