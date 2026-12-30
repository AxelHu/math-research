module

public import NormDual.Attainment
public import PriceCost

/-! The asymptotic dual of finite single-source certificates. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

/-- The data needed for the one-shot cost to be finite and positive. -/
structure Realizable (S : Model T) : Prop where
  expand (x : T) : UnitExpansion S x
  exists_slice : ∃ f, Slice S f

/-- Logarithmic asymptotic cost computed from finite derivations. -/
def logRate (S : Model T) (x y : T) : ℝ := Cost.rate (singleCost S) x y

namespace Realizable
variable (h : Realizable S)
include h

theorem cost : Cost S (singleCost S) :=
  singleCost_cost h.expand h.exists_slice

theorem limit (x y : T) :
    Tendsto (fun n : ℕ => singleCost S (x ^ n) (y ^ n) / n) atTop (𝓝 (logRate S x y)) :=
  h.cost.limit x y

/-- The maximum is attained on the price side, with no attainment hypothesis
    on the costs of individual linear combinations. -/
theorem dual (x y : T) :
    IsGreatest {r | ∃ f, Price S f ∧ f y - f x = r} (logRate S x y) :=
  h.cost.duality (fun _ hf => hf.slice.le_singleCost h.expand) x y

theorem price_le {f : T → ℝ} (hf : Price S f) (x y : T) : f y - f x ≤ logRate S x y :=
  (h.dual x y).2 ⟨f,hf,rfl⟩

theorem cancel (x y z : T) :
    logRate S (x*z) (y*z) = logRate S x y := h.cost.cancel x y z

theorem le_catalyst (x y z : T) : logRate S x y ≤ singleCost S (x*z) (y*z) :=
  h.cost.rate_le_catalyst x y z

/-- A finite cycling implementation suffices to identify the catalytic infimum.
    Its geometric construction uses labeled orthogonal sums in the paper. -/
theorem catalyst (x y : T)
    (cycle : ∀ (n : ℕ) (r : ℝ), 0 < n → singleCost S (x ^ n) (y ^ n) < n * r →
      ∃ z : T, singleCost S (x*z) (y*z) ≤ r) :
    IsGLB (range fun z : T => singleCost S (x*z) (y*z)) (logRate S x y) := by
  constructor
  · rintro _ ⟨z,rfl⟩
    exact h.le_catalyst x y z
  · intro a ha
    by_contra! he
    obtain ⟨r,hr,hra⟩ := exists_between he
    have t := (h.limit x y).eventually (gt_mem_nhds hr)
    obtain ⟨n,hn,ht⟩ := ((eventually_gt_atTop (0 : ℕ)).and t).exists
    have hs := (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp ht
    rw [mul_comm r] at hs
    obtain ⟨z,hz⟩ := cycle n r hn hs
    exact hra.not_ge ((ha ⟨z,rfl⟩).trans hz)

end Realizable

end PhasePrices
