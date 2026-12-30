module

public import PriceCore.Basic

/-! Taking pointwise limits without losing the norm axioms. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

/-- The logarithm of a normalized monotone norm, before imposing a product law. -/
structure Slice (S : Model T) (f : T → ℝ) : Prop where
  unit : f 1 = 0
  mono {x y : T} : S.step x y → f y ≤ f x
  scale (r : ℝ) (x : T) : f (S.scale r x) = r + f x
  tri {x y z : T} : S.sum x y z → exp (f z) ≤ exp (f x) + exp (f y)

theorem Gauge.slice {f : T → ℝ} (h : Gauge S f) : Slice S f :=
  ⟨h.unit, h.mono, h.scale, h.tri⟩

theorem Slice.bound {f : T → ℝ} (h : Slice S f) (x : T) :
    S.lower x ≤ f x := by
  simpa only [h.scale, h.unit, add_zero] using h.mono (S.project x)

section Limit
variable {I : Type*} {l : Filter I} [l.NeBot]
    {F : I → T → ℝ} {f : T → ℝ}

theorem Slice.limit (h : ∀ i, Slice S (F i))
    (lim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) : Slice S f where
  unit := tendsto_nhds_unique (lim 1) (by
    simp only [(show (fun i => F i 1) = fun _ => (0 : ℝ) from funext fun i => (h i).unit)]
    exact tendsto_const_nhds)
  mono {x y} hxy := le_of_tendsto_of_tendsto (lim y) (lim x)
    (Eventually.of_forall fun i => (h i).mono hxy)
  scale r x := by
    apply tendsto_nhds_unique (lim _)
    exact ((lim x).const_add r).congr (fun i => ((h i).scale r x).symm)
  tri {x y z} hxyz := by
    have t (a : T) : Tendsto (fun i => exp (F i a)) l (𝓝 (exp (f a))) :=
      (Real.continuous_exp.tendsto _).comp (lim a)
    exact le_of_tendsto_of_tendsto (t z) ((t x).add (t y))
      (Eventually.of_forall fun i => (h i).tri hxyz)

theorem Gauge.limit (h : ∀ i, Gauge S (F i))
    (lim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) : Gauge S f := by
  have a := Slice.limit (fun i => (h i).slice) lim
  exact ⟨a.unit, fun x y => le_of_tendsto_of_tendsto (lim (x * y)) ((lim x).add (lim y))
    (Eventually.of_forall fun i => (h i).sub x y), a.mono, a.scale, a.tri⟩

theorem Stable.limit (h : ∀ i, Stable (F i))
    (lim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) : Stable f := by
  intro x n
  apply tendsto_nhds_unique (lim _)
  exact ((lim x).const_mul (n : ℝ)).congr (fun i => (h i x n).symm)

end Limit

end PhasePrices
