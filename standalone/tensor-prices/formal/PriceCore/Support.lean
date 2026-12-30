module

public import PriceCore.Shift

/-! An equality supported on all common factors forces an extremal price. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

/-- The price difference y minus x is r after tensoring with any object. -/
def Supports (x y : T) (r : ℝ) (f : T → ℝ) : Prop :=
  ∀ t, f (t * y) = r + f (t * x)

variable {x y : T} {r : ℝ} {f : T → ℝ}

theorem Supports.limit {I : Type*} {l : Filter I} [l.NeBot] {F : I → T → ℝ} {g : T → ℝ}
    (hi : ∀ i, Supports x y r (F i)) (ht : ∀ t, Tendsto (fun i => F i t) l (𝓝 (g t))) :
    Supports x y r g := by
  intro t
  apply tendsto_nhds_unique (ht _)
  exact ((ht (t*x)).const_add r).congr (fun i => (hi i t).symm)

theorem Supports.closed : LimitClosed (Supports x y r) := by
  intro I l hl F g hi ht
  exact Supports.limit hi ht

theorem Supports.shift (hs : Supports x y r f) (a : T) (n : ℕ) :
    Supports x y r (PhasePrices.shift f a n) := by
  intro t
  unfold PhasePrices.shift
  rw [← mul_assoc, ← mul_assoc, hs]
  ring

/-- A power-stable supporting gauge can be replaced by a multiplicative
    one without changing the supported difference. -/
theorem support_price (hg : Gauge S f) (hp : Stable f) (hs : Supports x y r f) :
    ∃ g ≤ f, Price S g ∧ g y - g x = r := by
  obtain ⟨g, hle, ⟨h, hpow, hr⟩, hmin⟩ :=
    minimal_gauge (P := fun p => Stable p ∧ Supports x y r p)
      (LimitClosed.withStable (P := Supports x y r) Supports.closed) hg ⟨hp, hs⟩
  refine ⟨g, hle, ⟨h, ?_⟩, ?_⟩
  · intro a t
    have b := shift_blocks h hpow a
    have hnew : Supports x y r (Blocks.envelope (shift g a)) :=
      Supports.limit (hr.shift a) b.tendsto
    exact mul_of_shift_le h hpow
      (hmin ⟨b.gauge, b.stable, hnew⟩ (shift_le h hpow a)) t
  · have e := hr 1
    simp only [one_mul] at e
    linarith

end PhasePrices
