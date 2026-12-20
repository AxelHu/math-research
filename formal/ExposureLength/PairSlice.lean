import ExposureLength.PairFactor

/-! At most one cut after the initial support. A single auxiliary
form suffices to describe the terminal face, and can be chosen zero
when no further cut is allowed. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}

variable [FiniteDimensional ℝ E] {w : E →ₗ[ℝ] ℝ} {X : Set E}

def keep (K : Set E) (w : E →ₗ[ℝ] ℝ) := {x | x ∈ K ∧ w x ≤ 0}

def part (K : Set E) (u w : E →ₗ[ℝ] ℝ) := cut (cut K u) w

theorem take_one (hk : ConeHyp K) (hx : Region X) (u : E →ₗ[ℝ] ℝ) (hm : m ≤ 1) :
    ∃ w ∈ DualPos (cut K u), (m = 0 → w = 0) ∧ (∀ z ∈ X, w z ≤ 0) ∧
      terminal K X u m = part K u w := by
  rcases Nat.eq_zero_or_pos m with rfl|hp
  · refine ⟨0,fun _ _ => le_rfl,fun _ => rfl,fun _ _ => le_rfl,?_⟩
    exact Set.Subset.antisymm (fun _ hz => ⟨hz,rfl⟩) (fun _ hz => hz.1)
  have h1 : m = 1 := by omega
  subst m
  obtain ⟨w,hw,he⟩ := exposing_step X (cut K u)
  refine ⟨w,hw.1,by simp,hw.2,?_⟩
  rw [terminal,← descend_eq hx (cut_region (of_hyp hk) u)]
  exact he

theorem part_test (hk : ConeHyp K) (hu : u ∈ DualPos K) (hw : w ∈ DualPos (cut K u))
    (hzero : m = 0 → w = 0)
    (hp : nearby (keep K w) u (normals K (part K u w))) :
    ContactTest K m := by
  have hr : Region (keep K w) := by
    refine ⟨⟨hk.zero,(map_zero w).le⟩,?_,?_⟩
    · rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨hk.add hx hy,by rw [map_add]; exact add_nonpos hx' hy'⟩
    rintro t x ht ⟨hx,hx'⟩
    refine ⟨hk.scale ht hx,?_⟩
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht hx'
  have hclosed : IsClosed (keep K w) :=
    hk.closed.inter (isClosed_le w.continuous_of_finiteDimensional continuous_const)
  have hsub : terminal K (keep K w) u m ⊆ part K u w := by
    rw [terminal,← descend_eq hr (cut_region (of_hyp hk) u)]
    cases m with
    | zero =>
      intro x hx
      exact ⟨hx,by rw [hzero rfl]; rfl⟩
    | succ n =>
      intro x hx
      have hz : x ∈ step (keep K w) (cut K u) := descend_subset _ _ n hx
      exact ⟨hz.1,hz.2 w ⟨hw,fun _ hz' => hz'.2⟩⟩
  refine ⟨u,hu,keep K w,fun _ hz => hz.1,hr,hclosed,?_⟩
  intro ε hε
  obtain ⟨q,hq,hn,hx⟩ := hp ε hε
  exact ⟨q,⟨hq.1,fun _ hz => hq.2 _ (hsub hz)⟩,hn,hx⟩

end TangentChains.Pair
