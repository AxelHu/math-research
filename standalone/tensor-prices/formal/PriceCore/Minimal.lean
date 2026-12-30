module

public import PriceCore.Blocks
public import Mathlib.Order.Zorn

/-! Selecting a minimal gauge subject to pointwise closed conditions. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

universe u
variable {T : Type u} [CommMonoid T] {S : Model T}

/-- Additional requirements preserved by pointwise limits. -/
def LimitClosed (P : (T → ℝ) → Prop) : Prop :=
  ∀ {I : Type u} {l : Filter I} [l.NeBot] {F : I → T → ℝ} {f : T → ℝ},
    (∀ i, P (F i)) → (∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) → P f

/-- One may impose power stability, calibration on a submonoid, or a relation
    between the prices of two objects after multiplication by all test tensors. -/
theorem minimal_gauge {P : (T → ℝ) → Prop} (hc : LimitClosed P)
    {g : T → ℝ} (hg : Gauge S g) (pg : P g) :
    ∃ f ≤ g, Minimal (fun p => Gauge S p ∧ P p) f := by
  let A : Set (T → ℝ) := {p | Gauge S p ∧ P p}
  refine zorn_ge_nonempty₀ A ?_ g ⟨hg, pg⟩
  intro c hsub hchain y hy
  let : Nonempty c := ⟨⟨y, hy⟩⟩
  let : IsCodirectedOrder c := by
    constructor
    intro a b
    rcases hchain.total a.property b.property with h | h
    · exact ⟨b, h, le_rfl⟩
    · exact ⟨a, le_rfl, h⟩
  let F : c → T → ℝ := fun i => i.val
  have hg' (i : c) : Gauge S (F i) := (hsub i.property).1
  have hp (i : c) : P (F i) := (hsub i.property).2
  have hb (x : T) : BddBelow (range (fun i => F i x)) := by
    refine ⟨S.lower x, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hg' i).bound x
  let f : T → ℝ := fun x => ⨅ i, F i x
  have ht (x : T) : Tendsto (fun i => F i x) atBot (𝓝 (f x)) :=
    tendsto_atBot_ciInf (fun _ _ h => h x) (hb x)
  refine ⟨f, ⟨Gauge.limit hg' ht, hc hp ht⟩, ?_⟩
  intro z hz x
  exact ciInf_le (hb x) (⟨z,hz⟩ : c)

theorem LimitClosed.withStable {P : (T → ℝ) → Prop} (h : LimitClosed P) :
    LimitClosed (fun f => Stable f ∧ P f) := by
  intro I l hl F f hi ht
  exact ⟨Stable.limit (fun i => (hi i).1) ht, h (fun i => (hi i).2) ht⟩

end PhasePrices
