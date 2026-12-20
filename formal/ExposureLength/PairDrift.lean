import ExposureLength.PairTwo

/-! Two configurations for the product witnesses. The second
form need only be nonpositive on the zero face of the first. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


def escape [FiniteDimensional ℝ E] (K : Set E) :=
  ∃ g ∈ DualPos K, nearby K g (DualPos K)

def drift (K : Set E) :=
  ∃ u ∈ DualPos K, ∃ v : E →ₗ[ℝ] ℝ,
    (∀ x ∈ K, u x = 0 → v x ≤ 0) ∧ UnboundedRatio K u v

variable {w : V →ₗ[ℝ] ℝ}

theorem scale_ratio (hl : ConeHyp L) (hv : v ∈ DualPos L)
    (hz : ∀ y ∈ L, v y = 0 → w y ≤ 0) (hd : UnboundedRatio L v w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ y ∈ L, w y = a ∧ 0 < v y ∧ v y < b := by
  obtain ⟨y,hy,he⟩ := hd (a/b) (div_nonneg ha.le hb.le)
  have hw : 0 < w y := (mul_nonneg (div_nonneg ha.le hb.le) (hv y hy)).trans_lt he
  have hv' : 0 < v y := (hv y hy).lt_of_ne fun h => hw.not_ge (hz _ hy h.symm)
  have ht := div_pos ha hw
  refine ⟨(a / w y) • y,hl.scale ht.le hy,?_,?_,?_⟩
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw.ne']
  · rw [map_smul,smul_eq_mul]
    exact mul_pos ht hv'
  rw [div_mul_eq_mul_div,div_lt_iff₀ hb] at he
  rw [map_smul,smul_eq_mul,div_mul_eq_mul_div,div_lt_iff₀ hw,mul_comm b]
  exact he

theorem adjoin_max {J : Type*} {G : J → E →ₗ[ℝ] ℝ} {T : E → ℝ}
    (hm : MaximumOn K G T) (u : E →ₗ[ℝ] ℝ) :
    MaximumOn K (adjoin u G) (fun p => max (u p) (T p)) := by
  intro p hp
  constructor
  · rintro (_|i)
    · exact le_max_left _ _
    exact ((hm p hp).1 i).trans (le_max_right _ _)
  rcases le_total (T p) (u p) with h|h
  · exact ⟨none,(max_eq_left h).symm⟩
  obtain ⟨i,hi⟩ := (hm p hp).2
  exact ⟨some i,hi.trans (max_eq_right h).symm⟩

def two (u : E →ₗ[ℝ] ℝ) (v w : V →ₗ[ℝ] ℝ) (p : E × V) :=
  max (v p.2) (u p.1 - w p.2)

theorem two_max (K : Set E) (L : Set V) (u : E →ₗ[ℝ] ℝ) (v w : V →ₗ[ℝ] ℝ) :
    MaximumOn (K ×ˢ L) (adjoin (second E v) (fun _ : Unit => first V u - second E w))
      (two u v w) := by
  have hm : MaximumOn (K ×ˢ L) (fun _ : Unit => first V u - second E w)
      (fun p => u p.1 - w p.2) := fun _ _ => ⟨fun _ => le_rfl,(),rfl⟩
  exact adjoin_max hm (second E v)

theorem two_zero (hu : ∀ x ∈ K, ‖x‖ ≤ u x) (hv : v ∈ DualPos L)
    (hz : ∀ y ∈ L, v y = 0 → w y ≤ 0) {p : E × V} (hp : p ∈ K ×ˢ L)
    (he : two u v w p ≤ 0) : p.1 = 0 := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp he
  have hn := hz _ hp.2 ((hv _ hp.2).antisymm h1).symm
  exact norm_eq_zero.mp (le_antisymm ((hu _ hp.1).trans ((sub_nonpos.mp h2).trans hn))
    (norm_nonneg _))

end TangentChains.Pair
