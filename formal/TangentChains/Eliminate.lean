import TangentChains.Perturbation

/-! Exact elimination for a finite maximum. A lower and an upper
bound on one free scalar give a convex combination of the old forms. -/

noncomputable section
namespace TangentChains.Elimination

open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Finset (E →ₗ[ℝ] ℝ)} {f g : E →ₗ[ℝ] ℝ} {v : E}

def pair (v : E) (f g : E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] ℝ :=
  (g v - f v)⁻¹ • (g v • f - f v • g)

def reduced (A : Finset (E →ₗ[ℝ] ℝ)) (v : E) : Finset (E →ₗ[ℝ] ℝ) :=
  A.filter (fun f => f v = 0) ∪
    ((A.filter fun f => f v < 0) ×ˢ (A.filter fun g => 0 < g v)).image
      (fun q => pair v q.1 q.2)

theorem pair_iff (hf : f v < 0) (hg : 0 < g v) (x : E) (b : ℝ) :
    pair v f g x ≤ b ↔ (b - f x) / f v ≤ (b - g x) / g v := by
  have hd : 0 < g v - f v := sub_pos.mpr (hf.trans hg)
  simp only [pair,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  rw [inv_mul_le_iff₀ hd,div_le_iff_of_neg hf,div_mul_eq_mul_div,div_le_iff₀ hg]
  constructor <;> intro h <;> linarith only [h]

theorem between {α : Type*} (L U : Finset α) (a : α → ℝ)
    (h : ∀ i ∈ L, ∀ j ∈ U, a i ≤ a j) :
    ∃ t : ℝ, (∀ i ∈ L, a i ≤ t) ∧ (∀ j ∈ U, t ≤ a j) := by
  by_cases hl : L.Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image L a hl
    exact ⟨a i,hm,h i hi⟩
  by_cases hu : U.Nonempty
  · obtain ⟨j,_,hm⟩ := Finset.exists_min_image U a hu
    exact ⟨a j,fun i hi => (hl ⟨i,hi⟩).elim,hm⟩
  exact ⟨0,fun i hi => (hl ⟨i,hi⟩).elim,fun j hj => (hu ⟨j,hj⟩).elim⟩

theorem one_step (A : Finset (E →ₗ[ℝ] ℝ)) (v x : E) (b : ℝ) :
    (∃ t : ℝ, ∀ f ∈ A, f (x + t • v) ≤ b) ↔ ∀ f ∈ reduced A v, f x ≤ b := by
  constructor
  · rintro ⟨t,ht⟩ f hf
    rcases Finset.mem_union.mp hf with hf|hf
    · obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hf
      simpa [hz] using ht f hm
    obtain ⟨⟨f,g⟩,hh,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hl,hu⟩ := Finset.mem_product.mp hh
    obtain ⟨hf,hf'⟩ := Finset.mem_filter.mp hl
    obtain ⟨hg,hg'⟩ := Finset.mem_filter.mp hu
    have h1 := ht f hf
    have h2 := ht g hg
    simp only [map_add,map_smul,smul_eq_mul] at h1 h2
    exact (pair_iff hf' hg' x b).mpr (((div_le_iff_of_neg hf').mpr
      (le_sub_iff_add_le'.mpr h1)).trans ((le_div_iff₀ hg').mpr (le_sub_iff_add_le'.mpr h2)))
  intro h
  obtain ⟨t,hl,hu⟩ := between (A.filter (fun f => f v < 0)) (A.filter (fun g => 0 < g v))
    (fun f => (b - f x) / f v) (fun f hf g hg =>
      (pair_iff (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2 x b).mp
        (h _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(f,g),Finset.mem_product.mpr ⟨hf,hg⟩,rfl⟩))))
  refine ⟨t,?_⟩
  intro f hf
  rw [map_add,map_smul,smul_eq_mul,← le_sub_iff_add_le']
  rcases lt_trichotomy (f v) 0 with hneg|hz|hpos
  · exact (div_le_iff_of_neg hneg).mp (hl _ (Finset.mem_filter.mpr ⟨hf,hneg⟩))
  · rw [hz,mul_zero]
    exact sub_nonneg.mpr (h f (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf,hz⟩)))
  exact (le_div_iff₀ hpos).mp (hu _ (Finset.mem_filter.mpr ⟨hf,hpos⟩))

end TangentChains.Elimination
