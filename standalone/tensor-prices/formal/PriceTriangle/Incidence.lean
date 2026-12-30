module
public import PriceTriangle.Real

/-!
# Incidence form of the triangle estimate

Each family lists the readings on the singleton side of a cut, together
with the total mass of all cuts with this incidence. The labels are
x at A, y at B, and x+y at C. Thus the unseen coefficients are b,
a and a-b, respectively, up to signs which do not affect ranks.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Finset Module

/-- A finite list of cut incidences with nonnegative weights. -/
structure Incidence (I J : Type*) where
  hits : J → Finset I
  mass : J → ℝ
  nonneg : ∀ j, 0 ≤ mass j

namespace Incidence
variable {K U I J : Type*} [Field K] [AddCommGroup U] [Module K U]

/-- A cut charges exactly the dimension of the span of the unseen coefficients. -/
def charges (A : Incidence I J) (v : I → U) : Charges K U J where
  space j := Submodule.span K (v '' ↑(A.hits j))
  mass := A.mass
  nonneg := A.nonneg

variable [Fintype J]

/-- Integrated dimension of the spans. -/
def price (A : Incidence I J) (K : Type*) [Field K] [Module K U] (v : I → U) : ℝ :=
  (A.charges (K := K) v).cost

variable [DecidableEq I]

/-- Weight of all cuts charging a given reading. -/
def load (A : Incidence I J) (i : I) : ℝ :=
  ∑ j ∈ univ.filter (fun j => i ∈ A.hits j), A.mass j

theorem cover (A : Incidence I J) (v : I → U) (i : I) :
    ∃ s : Finset J, (A.charges (K := K) v).weight s = A.load i ∧
      ∀ j ∈ s, v i ∈ (A.charges (K := K) v).space j := by
  refine ⟨univ.filter (fun j => i ∈ A.hits j),rfl,?_⟩
  intro j hj
  exact Submodule.subset_span ⟨i,(mem_filter.mp hj).2,rfl⟩

end Incidence

variable {K V G I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [CommMonoid G] [Fintype I] [DecidableEq I] [Fintype J]

/-- A cut bound in terms of arbitrary incidences, allowing joint readings.
The geometric hypothesis concerns only the sum of the three loads.
In the triangular configuration this sum is at least the Fermat excess. -/
theorem incidence_bound (Ω : V →ₗ[K] Dual K V) (a b : I → Dual K V)
    (g : I → K → G) (u v w : V → G)
    (detect : ∀ x y, Balanced (factors a b g u v w) x y → Ω x y = 0)
    (A B C : Incidence I J) (κ : ℝ)
    (cover : ∀ i, κ ≤ A.load i + B.load i + C.load i) :
    κ * (finrank K Ω.range : ℝ) ≤
      2 * (A.price K b + B.price K a + C.price K (a - b)) := by
  rw [add_comm (A.price K b)]
  apply weighted_cuts Ω a b g u v w detect (B.charges a) (A.charges b) (C.charges (a-b))
  intro i
  obtain ⟨s,hs,ha⟩ := B.cover (K := K) a i
  obtain ⟨t,ht,hb⟩ := A.cover (K := K) b i
  obtain ⟨l,hl,hc⟩ := C.cover (K := K) (a-b) i
  refine ⟨s,t,l,?_,ha,hb,hc⟩
  rw [hs,ht,hl,add_comm (B.load i)]
  exact cover i

end PhasePrices.Triangle
