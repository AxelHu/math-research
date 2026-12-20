import ExposureLength.PairPoly

/-! A compactness step on the unit sphere converts local upper
bounds into one estimate homogeneous in the perturbing form. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


def admissible (K S : Set E) (a : E →ₗ[ℝ] ℝ) :=
  {w : E →L[ℝ] ℝ | (∀ x ∈ S, w x = 0) ∧ ∀ x ∈ K, a x = 0 → w x ≤ 0}

def control (K S : Set E) (a : E →ₗ[ℝ] ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ w ∈ admissible K S a, ∀ x ∈ K, w x ≤ c * ‖w‖ * a x

def domain (K S : Set E) (a : E →ₗ[ℝ] ℝ) (c : ℝ) :=
  {w : E →L[ℝ] ℝ | w ∈ admissible K S a → ∀ x ∈ K, w x ≤ c * a x}

theorem admissible_closed (K S : Set E) (a : E →ₗ[ℝ] ℝ) :
    IsClosed (admissible K S a) := by
  have he (x : E) : Continuous (fun w : E →L[ℝ] ℝ => w x) :=
    (ContinuousLinearMap.apply ℝ ℝ x).continuous
  simp only [admissible,Set.setOf_and,Set.setOf_forall]
  exact (isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (he x) continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (he x) continuous_const)

theorem control_of_local [FiniteDimensional ℝ E] {S : Set E}
    {a : E →ₗ[ℝ] ℝ} (ha : a ∈ DualPos K)
    (hl : ∀ u ∈ admissible K S a, u ≠ 0 → ∃ c, u ∈ interior (domain K S a c)) :
    control K S a := by
  let T := Metric.sphere (0 : E →L[ℝ] ℝ) 1 ∩ admissible K S a
  let U (c : ℝ) := interior (domain K S a c)
  have hc : IsCompact T := (isCompact_sphere _ _).inter_right (admissible_closed _ _ _)
  have hs : T ⊆ ⋃ c, U c := by
    rintro u ⟨hu,hu'⟩
    exact Set.mem_iUnion.mpr (hl u hu' fun e => by simp [e] at hu)
  have hm : Monotone U := by
    intro c d h
    exact interior_mono fun u hu hv x hx =>
      (hu hv x hx).trans (mul_le_mul_of_nonneg_right h (ha _ hx))
  obtain ⟨c,hc⟩ := hc.elim_directed_cover U (fun _ => isOpen_interior) hs hm.directed_le
  refine ⟨max c 1,one_pos.trans_le (le_max_right _ _),?_⟩
  intro u hu x hx
  by_cases he : u = 0
  · simp [he]
  have hpos := norm_pos_iff.mpr he
  have hi := inv_pos.mpr hpos
  have hv : ‖u‖⁻¹ • u ∈ admissible K S a := by
    refine ⟨fun y hy => ?_,fun y hy hy' => ?_⟩
    · simp [hu.1 y hy]
    exact mul_nonpos_of_nonneg_of_nonpos hi.le (hu.2 y hy hy')
  have ht : ‖u‖⁻¹ • u ∈ T := by
    refine ⟨?_,hv⟩
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hi,
      inv_mul_cancel₀ hpos.ne']
  have hb := interior_subset (hm (le_max_left c 1) (hc ht)) hv x hx
  change ‖u‖⁻¹ * u x ≤ max c 1 * a x at hb
  rw [inv_mul_le_iff₀ hpos] at hb
  rwa [mul_comm (max c 1),mul_assoc]

end TangentChains.Pair
