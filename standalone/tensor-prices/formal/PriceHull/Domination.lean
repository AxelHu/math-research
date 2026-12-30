module

public import PriceHull.Prices

/-!
# Simultaneous domination by one placement

The exterior inputs are stated separately. They concern ordinary prices
in a geodesic realization, the binary label tests, and the existence of
pointed metric and price limits obeying the convex-region diagonal law.
The chosen base point, auxiliary directions, and common placement in the
old hull are all derived in this module.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set Filter Topology MeasureTheory

variable {E X Y I J U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace X] [MetricSpace Y]

def pair {α : Type} (x : I → α) (z : J → α) : I ⊕ J → α := Sum.elim x z

theorem pair_map {α β : Type} (g : α → β) (p : I → α) (q : J → α) :
    g ∘ pair p q = pair (g ∘ p) (g ∘ q) := by
  funext i
  cases i <;> rfl

def Admissible (x : I → E) (z : J → E) : Prop := ∀ j, z j ∈ hull x

theorem pair_mem {x : I → E} {z : J → E} (hz : Admissible x z) :
    ∀ i, pair x z i ∈ hull x := by
  rintro (i | j)
  · exact old_mem x i
  · exact hz j

variable [Fintype I] [Nonempty I] [MeasurableSpace E]

/-- The tangent carries the limit prices and the usual diagonal law.
The latter is required only for one new label position at a time.
The measure absorbs the fixed width normalization. -/
structure TangentValues (μ : Measure (Ambient E)) {o : X} (T : Tangent o Y)
    (P : Prices U (I ⊕ J) X) (tag : J → U) where
  price : Prices U (I ⊕ J) Y
  lim : PriceLimit T P price
  labels : ∀ j, ∃ width : (I → Y) → Y → ℝ, FlatWidths μ width ∧
    ∀ x z, price (tag j) (pair x z) = width x (z j)

/-- Data of one same-scale extension in a geodesic realization.
Here `tag j` denotes the shared label on the old sites and the new site
`j`. The inequality `same` is the elementary scale test obtained by
discarding all other new labels from the full diagonal. -/
structure Realization (μ : Measure (Ambient E)) (x : I → E)
    (H : Prices U (I ⊕ J) E) (p : U → ℝ) (X : Type) [MetricSpace X] where
  cn : CN X
  chart : E → X
  flat : FlatOn chart (hull x)
  aux : J → X
  price : Prices U (I ⊕ J) X
  convex : ConvexPrices cn price
  agrees : ∀ A q, (∀ k, q k ∈ hull x) → price A (chart ∘ q) = H A q
  value : ∀ A, price A (pair (chart ∘ x) aux) = p A
  tag : J → U
  anchor : I
  same : ∀ j, p (tag j) ≤ H (tag j) (pair x (fun _ => x anchor))
  tangents : ∀ a ∈ interior (hull x), ∃ (Y : Type) (_ : MetricSpace Y)
    (T : Tangent (chart a) Y), Nonempty (TangentValues μ T price tag)

variable {x : I → E} {H : Prices U (I ⊕ J) E} {p : U → ℝ} {μ : Measure (Ambient E)}

theorem old_list_price (hH : Homogeneous H) (R : Realization μ x H p X)
    {a : E} (ha : a ∈ interior (hull x)) {T : Tangent (R.chart a) Y}
    (V : TangentValues μ T R.price R.tag) (z : J → E) (hz : Admissible x z) (A : U) :
    V.price A (pair (direction R.cn T ∘ R.chart ∘ x)
      (direction R.cn T ∘ R.chart ∘ z)) = H A (pair x z) := by
  have h := tangent_price_eq hH R.cn V.lim R.flat (convex_convexHull ℝ _)
    (interior_subset ha) R.agrees A _ (pair_mem hz)
  rw [pair_map, pair_map] at h
  exact h

theorem extra_list_bound (R : Realization μ x H p X)
    {a : E} {T : Tangent (R.chart a) Y}
    (V : TangentValues μ T R.price R.tag) (A : U) :
    V.price A (pair (direction R.cn T ∘ R.chart ∘ x)
      (direction R.cn T ∘ R.aux)) ≤ p A := by
  have h := tangent_price_le R.convex V.lim A (pair (R.chart ∘ x) R.aux)
  rw [pair_map, R.value] at h
  exact h

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsOpenPosMeasure]

theorem recover_in_tangent (hint : Integrable (fun g => ‖g‖) μ)
    (hH : Homogeneous H) (R : Realization μ x H p X)
    {a : E} (ha : a ∈ interior (hull x)) {T : Tangent (R.chart a) Y}
    (V : TangentValues μ T R.price R.tag) (j : J)
    (hd : DifferentiableAt ℝ (sqDist R.chart (R.aux j)) a) :
    ∃ z ∈ hull x, direction R.cn T (R.chart z) = direction R.cn T (R.aux j) := by
  obtain ⟨width,hw,hv⟩ := V.labels j
  have h₁ := (extra_list_bound R V (R.tag j)).trans (R.same j)
  have h₂ := old_list_price hH R ha V (fun _ => x R.anchor)
    (fun _ => old_mem x R.anchor) (R.tag j)
  rw [← h₂, hv, hv] at h₁
  exact recover_aux hint hw R.cn T R.flat ha _ hd R.anchor h₁

/-- One point list works for every tensor simultaneously, including all
mixed products. Coordinates are taken on the affine span of the base. -/
theorem simultaneous_domination [Countable J] (hint : Integrable (fun g => ‖g‖) μ)
    (ho : (interior (hull x)).Nonempty) (hH : Homogeneous H)
    (R : Realization μ x H p X) :
    ∃ z, Admissible x z ∧ ∀ A, H A (pair x z) ≤ p A := by
  obtain ⟨a,ha,hd⟩ := common_derivative R.flat ho R.aux
  obtain ⟨Y',m,T,⟨V⟩⟩ := R.tangents a ha
  choose z hz he using fun j => recover_in_tangent hint hH R ha V j (hd j)
  refine ⟨z,hz,fun A => ?_⟩
  have eq : direction R.cn T ∘ R.chart ∘ z = direction R.cn T ∘ R.aux := funext he
  rw [← old_list_price hH R ha V z hz A, eq]
  exact extra_list_bound R V A

end PhasePrices.Hull
