import QuarterGap.Law

/-! Cell probabilities and the information cost of adding a finite label. -/

noncomputable section

namespace QuarterGap.Law

open Finset Real

variable {A I J : Type*} [Fintype A] [DecidableEq I] [DecidableEq J]

def mass (P : Law A) (X : A → I) (i : I) :=
  ∑ a ∈ univ with X a = i, P.p a

def info (P : Law A) (X : A → I) (a : A) := -log (P.mass X (X a))

def entropy (P : Law A) (X : A → I) := P.avg (P.info X)

theorem mass_nonneg (P : Law A) (X : A → I) (i : I) : 0 ≤ P.mass X i :=
  sum_nonneg fun a _ => (P.pos a).le

theorem mass_pos (P : Law A) (X : A → I) (a : A) : 0 < P.mass X (X a) :=
  (P.pos a).trans_le (single_le_sum (fun x _ => (P.pos x).le) (by simp))

theorem mass_le_one (P : Law A) (X : A → I) (i : I) : P.mass X i ≤ 1 := by
  rw [← P.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => (P.pos a).le)

theorem info_nonneg (P : Law A) (X : A → I) (a : A) : 0 ≤ P.info X a :=
  neg_nonneg.mpr (log_nonpos (P.mass_nonneg _ _) (P.mass_le_one _ _))

theorem sum_mass (P : Law A) (X : A → I) : ∑ i ∈ univ.image X, P.mass X i = 1 := by
  unfold mass
  rw [sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem X ha), P.total]

theorem avg_of_mass (P : Law A) (X : A → I) (f : I → ℝ) :
    P.avg (fun a => f (X a) / P.mass X (X a)) = ∑ i ∈ univ.image X, f i := by
  rw [avg, ← sum_fiberwise_of_maps_to
    (t := univ.image X) (fun a ha => mem_image_of_mem X ha)]
  refine sum_congr rfl ?_
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  calc
    _ = ∑ b ∈ univ with X b = X a, P.p b * (f (X a) / P.mass X (X a)) := by
      refine sum_congr rfl fun b hb => ?_
      rw [(mem_filter.mp hb).2]
    _ = _ := by
      rw [← sum_mul]
      exact mul_div_cancel₀ _ (P.mass_pos X a).ne'

/-- Revealing an extra label costs at most the logarithm of its range. -/
theorem label_entropy (P : Law A) (X : A → I) (D : A → J)
    (s : Finset J) (hs : ∀ a, D a ∈ s) (hn : 0 < s.card) :
    P.entropy (fun a => (D a, X a)) ≤ P.entropy X + log s.card := by
  let Y := fun a => (D a, X a)
  have hpos (a) : 0 < P.mass X (X a) / P.mass Y (Y a) :=
    div_pos (P.mass_pos _ _) (P.mass_pos _ _)
  have hsub : univ.image Y ⊆ s ×ˢ univ.image X := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨hs a,mem_image_of_mem X (mem_univ a)⟩
  have hsum : P.avg (fun a => P.mass X (X a) / P.mass Y (Y a)) ≤ s.card := by
    rw [show P.avg (fun a => P.mass X (X a) / P.mass Y (Y a)) =
        ∑ i ∈ univ.image Y, P.mass X i.2 from P.avg_of_mass Y (fun i => P.mass X i.2)]
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => P.mass_nonneg X i.2)).trans
    rw [sum_product]
    simp [P.sum_mass]
  have hlog := P.log_bound hpos (by exact_mod_cast hn) hsum
  have he (a) : log (P.mass X (X a) / P.mass Y (Y a)) = P.info Y a - P.info X a := by
    rw [log_div (P.mass_pos X a).ne' (P.mass_pos Y a).ne',info,info]
    ring
  simp only [he,avg_sub] at hlog
  change P.avg (P.info Y) ≤ P.avg (P.info X) + _
  linarith

end QuarterGap.Law
