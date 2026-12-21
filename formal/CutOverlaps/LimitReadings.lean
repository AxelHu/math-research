import CutOverlaps.LimitPoint
import CutOverlaps.Presentation

/-! Each continuous real coordinate of the limit is measurable
as a pointwise limit of finite prefix readings. No measurable
structure on the compact domain is needed. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Shrinking

variable {A X I : Type*} [MetricSpace X] [CompactSpace X] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A → Action X} (h : Shrinking f) (x₀ : X)

theorem measurable (φ : X → ℝ) (c : Continuous φ) :
    Measurable (fun w => φ (h.limitPoint x₀ w)) := by
  let u : ℕ → Path A → ℝ := fun n w => φ ((multiply f n w).map x₀)
  apply measurable_of_tendsto_metrizable (f := u)
  · intro n E _
    have eq : u n ⁻¹' E = prefixEvent (fun v : Word A n => φ ((point f n v).map x₀) ∈ E) := by
      ext w
      change φ ((multiply f n w).map x₀) ∈ E ↔ φ ((point f n (block 0 n w)).map x₀) ∈ E
      rw [point_eq]
    rw [eq]
    exact prefix_measurable _
  exact tendsto_pi_nhds.mpr fun w => c.continuousAt.tendsto.comp (h.tends x₀ w)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bound [Fintype I] (φ : I → X → ℝ) (c : ∀ i, Continuous (φ i)) :
    ∃ R : ℝ, ∀ x i, |φ i x| ≤ R := by
  have compact : IsCompact (⋃ i, range (φ i)) :=
    isCompact_iUnion (fun i => isCompact_range (c i))
  obtain ⟨R,_,all⟩ := compact.isBounded.exists_pos_norm_le
  refine ⟨R,?_⟩
  intro x i
  have value := all (φ i x) (mem_iUnion.mpr ⟨i,mem_range_self x⟩)
  rwa [Real.norm_eq_abs] at value

variable [Fintype I]

def coding (φ : I → X → ℝ) (c : ∀ i, Continuous (φ i)) : Phase.Coding A I where
  value w i := φ i (h.limitPoint x₀ w)
  measurable i := h.measurable x₀ _ (c i)
  bound := (bound φ c).choose
  bounded _ _ := (bound φ c).choose_spec _ _
  future x y eq := by rw [h.depends x₀ x y eq]

def coordinates {K : Set X} (closed : IsClosed K) (live : K.Nonempty)
    (inv : ∀ a, MapsTo (f a).map K K)
    (φ : I → X → ℝ) (c : ∀ i, Continuous (φ i))
    (up : ∀ x y i, |φ i x - φ i y| ≤ dist x y)
    (down : ∀ x ∈ K, ∀ y ∈ K, ∀ r : ℝ, 0 ≤ r →
      (∀ i, |φ i x - φ i y| ≤ r) → dist x y ≤ 2*r) :
    Phase.Presentation f I where
  coding := h.coding x₀ φ c
  point := h.limitPoint x₀
  step := h.step x₀
  upper _ _ := up _ _
  lower x y := down _ (h.in_closed x₀ closed live inv x) _ (h.in_closed x₀ closed live inv y)

end CutOverlaps.Components.Shrinking
