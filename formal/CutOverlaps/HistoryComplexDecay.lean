import CutOverlaps.HistoryComplexHull
import RealMultipliers.Uniform
import Mathlib.Analysis.Complex.Liouville

/-! Uniform exponential decay on an arbitrary open domain.
A single innermost letter enters a common bounded subdomain.
Cauchy's estimate on a thickening then gives the same exponent
for derivatives on every compact subset of the original domain. -/
noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.History

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem open_diameter [Finite A] (family : OpenFamily Δ φ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ w : List A, w ≠ [] → ∀ x ∈ Δ, ∀ y ∈ Δ,
        dist (word φ w x) (word φ w y) ≤ C * q ^ w.length := by
  obtain ⟨U,G,_,into⟩ := bounded_restriction family
  obtain ⟨q,hq,q1,⟨C,hC,diameter⟩,_⟩ := G.uniform_decay
  let D := max C (diam U)
  have hd : C ≤ D := le_max_left _ _
  refine ⟨q,hq,q1,D / q,div_pos (hC.trans_le hd) hq,?_⟩
  intro w hw x hx y hy
  obtain h | ⟨u,i,eq⟩ := List.eq_nil_or_concat w
  · exact (hw h).elim
  rw [eq,List.concat_eq_append,word_append,List.length_append,List.length_singleton,
    pow_succ,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hq.ne']
  change dist (word φ u (φ i x)) (word φ u (φ i y)) ≤ D * q ^ u.length
  by_cases h : u = []
  · subst u
    simp only [word,id_eq,List.length_nil,pow_zero,mul_one]
    exact (dist_le_diam_of_mem G.domain.bounded (into i hx) (into i hy)).trans (le_max_right _ _)
  exact (diameter u h _ (into i hx) _ (into i hy)).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))

theorem open_decay [Finite A] (family : OpenFamily Δ φ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (∃ C : ℝ, 0 < C ∧ ∀ w : List A, w ≠ [] → ∀ x ∈ Δ, ∀ y ∈ Δ,
        dist (word φ w x) (word φ w y) ≤ C * q ^ w.length) ∧
      ∀ K ⊆ Δ, IsCompact K → ∃ M : ℝ, 0 < M ∧ ∀ w : List A, ∀ x ∈ K,
        ‖deriv (word φ w) x‖ ≤ M * q ^ w.length := by
  obtain ⟨q,hq,q1,C,hC,diameter⟩ := open_diameter family
  refine ⟨q,hq,q1,⟨C,hC,diameter⟩,?_⟩
  intro K sub compact
  obtain ⟨r,hr,room⟩ := compact.exists_cthickening_subset_open family.op sub
  refine ⟨max 1 (C/r),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro w x hx
  by_cases h : w = []
  · subst w
    simp [word]
  have disk : closedBall x r ⊆ Δ := (closedBall_subset_cthickening hx r).trans room
  have hd : DifferentiableOn ℂ (fun z => word φ w z - word φ w x) (closedBall x r) :=
    ((family.hol w).differentiableOn.mono disk).sub_const _
  have estimate := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := C * q ^ w.length) hr
    (hd.diffContOnCl_ball Subset.rfl) (fun z hz => by
      rw [← dist_eq_norm]
      exact diameter w h z (disk (sphere_subset_closedBall hz)) x (sub hx))
  rw [deriv_sub_const,mul_div_right_comm] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end CutOverlaps.History
