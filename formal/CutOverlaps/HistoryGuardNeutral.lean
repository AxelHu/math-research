import CutOverlaps.HistoryGuardCluster

/-! A single place restriction has at most cubic loss. Places
with a non-isometric slope incur no thinning at all. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

namespace Bundle
variable (X : Bundle q) (v : AbsoluteValue ℂ ℝ)

def fits (S : Set ℂ) (E : Finset (List A)) :=
  ∀ w ∈ E, ∀ u ∈ E, w ≠ u → X.clash w u → X.gap w u ∈ S

theorem norm_gap (same : ∀ a, v (q.a a) = 1) (hw : w ∈ X.W) (u : List A) :
    v (X.gap w u) = v (shift q w - shift q u) := by
  rw [gap,map_div₀,map_mul,←X.same w hw,G,unit v same,unit v same,mul_one,div_one]

end Bundle

namespace Series
variable [Fintype A] (v : AbsoluteValue ℂ ℝ) (r : Series q s)

theorem choose_bound
    (kind : IsNonarchimedean v ∨ ∃ σ : ℂ →+* ℂ, ∀ x, v x = ‖σ x‖) (z : List A) :
    ∃ B : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      ∀ E ⊆ r.W i, E.Nonempty → ∃ H ⊆ E, H.Nonempty ∧
        (r.bundle t z i).fits {x | v x ≤ B} H ∧
        (E.card : ℝ) ≤ ((r.n i:ℝ)+1)^3 * H.card := by
  have easy (i : ℕ) (E : Finset (List A)) :
      (E.card : ℝ) ≤ ((r.n i:ℝ)+1)^3 * E.card :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  by_cases h : ∃ a, v (q.a a) ≠ 1
  · refine ⟨1,?_⟩
    filter_upwards [active v r h z 1 zero_lt_one] with t ht
    filter_upwards [ht] with i hi
    exact fun E sub ne => ⟨E,Finset.Subset.refl _,ne,
      fun w hw u hu _ hit => hi w (sub hw) u (sub hu) hit,easy i E⟩
  push Not at h
  obtain ⟨B,pb,b⟩ := digit v q
  rcases kind with na | ⟨σ,eq⟩
  · refine ⟨B,Eventually.of_forall fun t => Eventually.of_forall fun i E sub ne =>
      ⟨E,Finset.Subset.refl _,ne,?_,easy i E⟩⟩
    intro w hw u _ _ _
    change v _ ≤ B
    rw [(r.bundle t z i).norm_gap v h (sub hw) u,sub_eq_add_neg]
    refine (na _ _).trans (max_le (nonarch v h na pb b w) ?_)
    rw [v.map_neg]
    exact nonarch v h na pb b u
  refine ⟨2,Eventually.of_forall fun t => ?_⟩
  filter_upwards [r.top.eventually (cluster (ι := List A) (B := B))] with i bins
  intro E sub ne
  have bounded (u) (hu : u ∈ E) : ‖σ (shift q u)‖ ≤ (r.n i : ℝ)*B := by
    rw [←eq,←r.len i u (sub hu)]
    simpa only [mul_one] using translation v (w := u) (H := 1) b
      (fun j _ => (unit v h (u.take j)).le)
  obtain ⟨H,inside,small,price⟩ := bins E ne _ bounded
  have live : H.Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty,Nat.cast_zero,mul_zero] at price
    exact (Nat.cast_pos.mpr (Finset.card_pos.mpr ne)).not_ge price
  refine ⟨H,inside,live,?_,price⟩
  intro w hw u hu _ _
  change v _ ≤ 2
  rw [(r.bundle t z i).norm_gap v h (sub (inside hw)) u,eq,map_sub,←dist_eq_norm]
  exact small w hw u hu

end Series

end CutOverlaps.History.Sets.Guard
