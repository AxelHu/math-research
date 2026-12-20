import PlaneGap.Information

/-! Charging one observed step by the number of children that meet an event. -/

noncomputable section

namespace PlaneGap

open Finset Real

namespace View

variable {A B : Type*} [Fintype A] [DecidableEq B] (F : View A B)

def localSet (T : Finset A) (j : ℕ) (b : B) := T.filter fun x => F.obs j x = b

def children (T : Finset A) (j : ℕ) (b : B) :=
  (F.localSet T j b).image (F.obs (j+1))

def cover (T : Finset A) (j : ℕ) :=
  univ.filter fun x => F.obs j x ∈ T.image (F.obs j)

theorem mem_cover (T : Finset A) (j : ℕ) (x : A) :
    x ∈ F.cover T j ↔ ∃ y ∈ T, F.obs j y = F.obs j x := by
  simp [cover]

theorem children_cover (T : Finset A) {i j : ℕ} (h : i < j) (b : B) :
    F.children (F.cover T j) i b ⊆ F.children T i b := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hyx⟩ := (F.mem_cover T j x).mp hx1
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,(F.refines h.le hyx).trans hx2⟩,
    F.refines h hyx⟩

end View

namespace Law

variable {A B : Type*} [Fintype A] [DecidableEq B]
  (P : Law A) (F : View A B)

theorem cell_at_pos (hp : ∀ x, 0 < P.p x) (j : ℕ) (x : A) :
    0 < P.cell F j (F.obs j x) :=
  (hp x).trans_le (single_le_sum (f := P.p) (fun y _ => P.nonneg y)
    (mem_filter.mpr ⟨mem_univ _, rfl⟩))

theorem child_cost (hp : ∀ x, 0 < P.p x) (j : ℕ) (T : Finset A) (u : B) :
    (∑ x ∈ F.localSet T j u, P.p x * exp (P.info F j x)) ≤ 1 := by
  by_cases h : F.localSet T j u = ∅
  · simp [h]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h
  have hc := P.cell_at_pos F hp j a
  rw [(mem_filter.mp ha).2] at hc
  calc
    _ = (∑ x ∈ F.localSet T j u, P.p x) * (P.cell F j u)⁻¹ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [info, (mem_filter.mp hx).2, exp_neg, exp_log hc]
    _ ≤ P.cell F j u * (P.cell F j u)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hc.le)
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · exact fun x _ _ => P.nonneg x
    _ = 1 := mul_inv_cancel₀ hc.ne'

theorem local_cost (hp : ∀ x, 0 < P.p x) (j : ℕ) (T : Finset A) (u : B) :
    (∑ x ∈ F.localSet T j u, P.p x * exp (P.info F (j+1) x)) ≤
      ((F.children T j u).card : ℝ) := by
  have hm : ∀ x ∈ F.localSet T j u, F.obs (j+1) x ∈ F.children T j u :=
    fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _ ∈ F.children T j u, (1 : ℝ) :=
      sum_le_sum fun v _ => P.child_cost F hp _ _ v
    _ = _ := by simp

end Law

end PlaneGap
