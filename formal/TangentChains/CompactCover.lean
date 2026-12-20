import TangentChains.Halfspace
import TangentChains.Separating

/-! Uniform positive margins on compact sets without common zeros,
and the extension from the unit section to the entire cone. -/

noncomputable section
namespace TangentChains

open scoped Classical

variable {X ι : Type*} [TopologicalSpace X] {S : Set X}

theorem compact_cover (hs : IsCompact S) (g : X → ℝ) (hg : Continuous g)
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    (hp : ∀ x ∈ S, ∃ i, 0 < f i x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∃ i, g x < C * f i x := by
  let U (c : ℝ) := {x | ∃ i, 0 < f i x ∧ g x < c * f i x}
  have ho (c : ℝ) : IsOpen (U c) := by
    simp only [U,Set.setOf_exists,Set.setOf_and]
    exact isOpen_iUnion fun i => (isOpen_lt continuous_const (hf i)).inter
      (isOpen_lt hg (continuous_const.mul (hf i)))
  have hsub : S ⊆ ⋃ c, U c := by
    intro x hx
    obtain ⟨i,hi⟩ := hp x hx
    exact Set.mem_iUnion.mpr ⟨g x / f i x + 1,i,hi,(div_lt_iff₀ hi).mp
      (lt_add_one _)⟩
  have hm : Monotone U := by
    rintro a b hab x ⟨i,hi,he⟩
    exact ⟨i,hi,he.trans_le (mul_le_mul_of_nonneg_right hab hi.le)⟩
  obtain ⟨c,hc⟩ := hs.elim_directed_cover U ho hsub hm.directed_le
  refine ⟨max c 1,one_pos.trans_le (le_max_right _ _),?_⟩
  intro x hx
  obtain ⟨i,_,hi⟩ := hm (le_max_left c 1) (hc hx)
  exact ⟨i,hi⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ}

theorem ConeHyp.margin_without_zero (hc : ConeHyp K)
    (hp : ∀ p ∈ K, p ≠ 0 → ∃ i, 0 < F i p) (h : E →ₗ[ℝ] ℝ) : Margin K F h := by
  have hs := (isCompact_sphere (0 : E) 1).inter_right hc.closed
  have hg : ∀ p ∈ Metric.sphere (0 : E) 1 ∩ K, ∃ i, 0 < F i p := by
    intro p hy
    refine hp p hy.2 fun he => ?_
    have hm := hy.1
    simp [he] at hm
  obtain ⟨C,hC,hb⟩ := compact_cover hs h h.continuous_of_finiteDimensional
    (fun i => F i) (fun _ => LinearMap.continuous_of_finiteDimensional _) hg
  refine ⟨C,hC,?_⟩
  intro p hpk hh
  have hn : p ≠ 0 := by
    rintro rfl
    exact hh.ne' (map_zero h)
  have hu := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hsph : ‖p‖⁻¹ • p ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hu,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  obtain ⟨i,hi⟩ := hb _ ⟨hsph,hc.scale hu.le hpk⟩
  change h (‖p‖⁻¹ • p) < C * F i (‖p‖⁻¹ • p) at hi
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm C] at hi
  exact ⟨i,le_of_mul_le_mul_left hi.le hu⟩

end TangentChains
