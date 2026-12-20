import PlaneGap.Strip

/-! A continuum of tests may be chosen separately in each coarse cell.
Select witnesses only on the failing cells. No topology or attainment
hypothesis on the family of tests is needed. -/

noncomputable section

namespace PlaneGap

open Finset Real

variable {A B D : Type*} [Fintype A] [DecidableEq B]
  (P : Law A) (b : A → B) (T : D → A → Bool) (S : A → ℝ) (K : ℝ)

def testUnion (r : B → D) := univ.filter fun x => T (r (b x)) x = true

def parent (u : B) := ∑ x with b x = u, P.p x

def surviving (u : B) (t : D) :=
  ∑ x with b x = u ∧ T t x = true ∧ K ≤ S x, P.p x

theorem surviving_bound (u : B) (r : B → D) :
    exp K * surviving P b T S K u (r u) ≤
    ∑ x ∈ testUnion b T r with b x = u, P.p x * exp (S x) := by
  rw [surviving,mul_sum]
  calc
    _ ≤ ∑ x with b x = u ∧ T (r u) x = true ∧ K ≤ S x, P.p x * exp (S x) := by
      apply sum_le_sum
      intro x hx
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mem_filter.mp hx).2.2.2)
        (P.nonneg x)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨_,hu,ht,_⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [hu]⟩,hu⟩
      · exact fun x _ _ => mul_nonneg (P.nonneg x) (exp_pos _).le

theorem simultaneous [Fintype B] [Nonempty D] (C L : ℝ) (hL : 0 < L)
    (h : ∀ r : B → D, ∑ x ∈ testUnion b T r, P.p x * exp (S x) ≤ C) :
    ∃ bad : Finset B, (∑ u ∈ bad, parent P b u) ≤ C / L ∧
      ∀ u ∉ bad, ∀ t : D,
        surviving P b T S K u t ≤ L * parent P b u / exp K := by
  classical
  let fail (u : B) (t : D) :=
    L * parent P b u / exp K < surviving P b T S K u t
  let bad := univ.filter fun u => ∃ t, fail u t
  have pick (u : B) : ∃ t, u ∈ bad → fail u t := by
    by_cases hu : u ∈ bad
    · obtain ⟨t,ht⟩ := (mem_filter.mp hu).2
      exact ⟨t,fun _ => ht⟩
    · exact ⟨Classical.arbitrary _,fun h' => (hu h').elim⟩
  choose r hr using pick
  refine ⟨bad,?_,?_⟩
  · rw [le_div_iff₀ hL,mul_comm,mul_sum]
    have he := h r
    rw [← sum_fiberwise _ b] at he
    apply le_trans _ he
    calc
      _ ≤ ∑ u ∈ bad, ∑ x ∈ testUnion b T r with b x = u,
          P.p x * exp (S x) := by
        apply sum_le_sum
        intro u hu
        have ht := (div_lt_iff₀ (exp_pos _)).mp (hr u hu)
        rw [mul_comm _ (exp K)] at ht
        exact ht.le.trans (surviving_bound P b T S K u r)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (exp_pos _).le)
  · intro u hu t
    exact le_of_not_gt (fun hh => hu (mem_filter.mpr ⟨mem_univ u, t, hh⟩))

end PlaneGap
