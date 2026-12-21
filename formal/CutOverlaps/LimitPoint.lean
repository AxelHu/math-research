import CutOverlaps.UniformShrink

/-! The canonical path point is the limit of finite products.
It obeys the one-letter recursion and all its values belong
to every nonempty closed invariant subset of the domain. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Shrinking

variable {A X : Type*} [MetricSpace X] [CompactSpace X] [Fintype A] [Nonempty A]
    {f : A → Action X} (h : Shrinking f) (x₀ : X)

include h in
theorem converges (w : Path A) :
    ∃ x : X, Tendsto (fun n => (multiply f n w).map x₀) atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε pos
  obtain ⟨N,shrink⟩ := (h.uniform pos).exists
  refine ⟨N,?_⟩
  intro n large
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [multiply_add,Action.product_apply]
  exact shrink _ _ _

def limitPoint (w : Path A) := (h.converges x₀ w).choose

theorem tends (w : Path A) :
    Tendsto (fun n => (multiply f n w).map x₀) atTop (𝓝 (h.limitPoint x₀ w)) :=
  (h.converges x₀ w).choose_spec

theorem depends (w v : Path A) (eq : ∀ j, 0 ≤ j → w j = v j) :
    h.limitPoint x₀ w = h.limitPoint x₀ v := by
  refine tendsto_nhds_unique (h.tends x₀ w) ?_
  refine (h.tends x₀ v).congr' (Eventually.of_forall fun n => ?_)
  have same : block 0 n v = block 0 n w := by
    funext i
    exact (eq (0+(i.val:ℤ)) (by omega)).symm
  rw [multiply_depends f n same]

theorem step (w : Path A) :
    (f (w 0)).map (h.limitPoint x₀ (shift 1 w)) = h.limitPoint x₀ w := by
  have seq := (f (w 0)).map.continuous.continuousAt.tendsto.comp (h.tends x₀ (shift 1 w))
  refine tendsto_nhds_unique seq ?_
  refine ((h.tends x₀ w).comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun n => ?_)
  change (multiply f (n+1) w).map x₀ =
    (f (w 0)).map ((multiply f n (shift 1 w)).map x₀)
  rw [Nat.add_comm,multiply_add,Action.product_apply]
  simp [multiply]

theorem same_seed (w : Path A) (y₀ : X) :
    h.limitPoint x₀ w = h.limitPoint y₀ w := by
  have lim := (h.tends x₀ w).dist (h.tends y₀ w)
  by_contra ne
  have lt := dist_pos.mpr ne
  have inside := lim.eventually (lt_mem_nhds (half_lt_self lt))
  obtain ⟨n,lo,hi⟩ := (inside.and (h.uniform (half_pos lt))).exists
  exact (hi w x₀ y₀).not_ge lo.le

omit [CompactSpace X] [Fintype A] [Nonempty A] in
theorem preserves {K : Set X} (inv : ∀ a, MapsTo (f a).map K K) (w : Path A) (n : ℕ) :
    MapsTo (multiply f n w).map K K := by
  induction n with
  | zero => exact mapsTo_id K
  | succ n ih => exact ih.comp (inv (w n))

theorem in_closed {K : Set X} (closed : IsClosed K) (live : K.Nonempty)
    (inv : ∀ a, MapsTo (f a).map K K) (w : Path A) :
    h.limitPoint x₀ w ∈ K := by
  obtain ⟨y₀,hy⟩ := live
  rw [h.same_seed x₀ w y₀]
  exact closed.mem_of_tendsto (h.tends y₀ w)
    (Eventually.of_forall fun n => (preserves inv w n) hy)

end CutOverlaps.Components.Shrinking
