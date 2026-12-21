import CutOverlaps.CirclePropagation

/-! Propagate the bound through a connected compact core.
The number of steps is independent of the function and
the polynomial equation. -/

noncomputable section
open Set Metric Filter Topology
namespace CutOverlaps.Barrier

variable {c x y : ℂ} {r : ℝ} {U I : Set ℂ} {a b : ℕ}

def Reach (U : Set ℂ) (r : ℝ) (c y : ℂ) (a : ℕ) : Prop :=
  ∀ n f, Equation n f U → DifferentiableOn ℂ f U →
    ∀ M : ℝ, 0 < M → (∀ z ∈ ball c r, ‖f z‖ ≤ M) →
      ∀ z ∈ ball y r, ‖f z‖ ≤ M * 2^(a * loss n)

theorem Reach.more (h : Reach U r c x a) (le : a ≤ b) : Reach U r c x b := by
  intro n f eq diff M pos small z hz
  exact (h n f eq diff M pos small z hz).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ le))
      pos.le)

theorem Reach.step (h : Reach U r c x a) (pos : 0 < r) (inside : ball x (3*r) ⊆ U)
    (close : dist y x < r) : Reach U r c y (a+1) := by
  intro n f eq diff M pm small z hz
  have inner := h n f eq diff M pm small
  have near : z ∈ ball x (2*r) :=
    mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith only [mem_ball.mp hz,close]))
  rw [add_mul,one_mul,pow_add,←mul_assoc]
  exact eq.grow diff pos inside (by positivity) inner near

theorem connected (conn : IsPreconnected I) (start : c ∈ I) (pos : 0 < r)
    (room : ∀ x ∈ I, ball x (4*r) ⊆ U) : ∀ x ∈ I, ∃ a, Reach U r c x a := by
  let V := {x | ∃ a, Reach U r c x a}
  have self : c ∈ V := by
    refine ⟨0,?_⟩
    intro n f eq diff M pm small z hz
    simpa using small z hz
  have open_v (x) (hx : x ∈ I) (yes : x ∈ V) : x ∈ interior V := by
    obtain ⟨a,h⟩ := yes
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ball_mem_nhds x pos] with y hy
    exact ⟨a+1,h.step pos ((ball_subset_ball (by linarith only [pos])).trans (room x hx))
      (mem_ball.mp hy)⟩
  have cover : I ⊆ interior V ∪ interior Vᶜ := by
    intro x hx
    by_cases yes : x ∈ V
    · exact Or.inl (open_v x hx yes)
    refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [ball_mem_nhds x pos] with y hy
    rintro ⟨a,h⟩
    apply yes
    refine ⟨a+1,h.step pos ?_ ((dist_comm x y).trans_lt (mem_ball.mp hy))⟩
    intro z hz
    exact room x hx (mem_ball.mpr ((dist_triangle z y x).trans_lt
      (by linarith only [mem_ball.mp hz,mem_ball.mp hy])))
  have dis : Disjoint (interior V) (interior Vᶜ) :=
    (disjoint_compl_right (a := V)).mono interior_subset interior_subset
  exact (conn.subset_left_of_subset_union isOpen_interior isOpen_interior dis cover
    ⟨c,start,open_v c start self⟩).trans interior_subset

theorem uniform (compact : IsCompact I) (conn : IsPreconnected I)
    (start : c ∈ I) (pos : 0 < r) (room : ∀ x ∈ I, ball x (4*r) ⊆ U) :
    ∃ a, ∀ x ∈ I, Reach U r c x a := by
  have hit := connected conn start pos room
  apply compact.induction_on (p := fun S => ∃ a, ∀ x ∈ S, Reach U r c x a)
  · exact ⟨0,by simp⟩
  · rintro _ _ sub ⟨a,h⟩
    exact ⟨a,fun _ hx => h _ (sub hx)⟩
  · rintro _ _ ⟨a,h⟩ ⟨b,k⟩
    refine ⟨max a b,?_⟩
    rintro x (hx|hx)
    · exact (h x hx).more (le_max_left _ _)
    exact (k x hx).more (le_max_right _ _)
  intro x hx
  obtain ⟨a,h⟩ := hit x hx
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x pos),a+1,
    fun _ hy => h.step pos ((ball_subset_ball (by linarith only [pos])).trans (room x hx))
      (mem_ball.mp hy)⟩

end CutOverlaps.Barrier
