module

public import PriceHull.Domination

/-!
# Minimal extensions and assisted minima

The base system is a family of prices on placements. External inputs are
the metric realization of each extension, the same-scale status of old
hull placements, and the price extension theorem when an assisted
minimum is claimed. The common minimizer argument is independent of
the coefficient field.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set MeasureTheory

variable {E I J U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : I → E} {H : Prices U (I ⊕ J) E} {extensions : Set (U → ℝ)}

/-- No point can get weakly closer to all old sites than a point of
their convex hull. Only the latter point has to belong to the hull. -/
theorem closer_to_all {s t : E} (ht : t ∈ hull x)
    (h : ∀ i, dist s (x i) ≤ dist t (x i)) : s = t := by
  let A := {v : E | dist v s ^ 2 ≤ dist v t ^ 2}
  have hc : Convex ℝ A := by
    intro a ha b hb r u hr hu hsum
    change dist a s ^ 2 ≤ dist a t ^ 2 at ha
    change dist b s ^ 2 ≤ dist b t ^ 2 at hb
    change dist (r • a + u • b) s ^ 2 ≤ dist (r • a + u • b) t ^ 2
    rw [show r • a + u • b = bary a b u by unfold bary; rw [show 1-u = r by linarith],
      bary_sq, bary_sq]
    exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
      (mul_le_mul_of_nonneg_left hb hu)) le_rfl
  have hs : range x ⊆ A := by
    rintro _ ⟨i,rfl⟩
    change dist (x i) s ^ 2 ≤ dist (x i) t ^ 2
    rw [dist_comm _ s, dist_comm _ t]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (h i)
  have hh : dist t s ^ 2 ≤ dist t t ^ 2 := convexHull_min hs hc ht
  rw [dist_self] at hh
  exact (dist_eq_zero.mp (le_antisymm ((sq_le_sq₀ dist_nonneg le_rfl).mp hh) dist_nonneg)).symm

def evaluation (H : Prices U (I ⊕ J) E) (x : I → E) (z : J → E) : U → ℝ :=
  fun A => H A (pair x z)

/-- Ordinary binary wires, with an arbitrary positive price per unit. -/
def WireTests (H : Prices U (I ⊕ J) E) (x : I → E) : Prop :=
  ∀ j i, ∃ A c, 0 < c ∧ ∀ z, Admissible x z →
    H A (pair x z) = c * dist (z j) (x i)

theorem placement_rigid (hw : WireTests H x) {s t : J → E}
    (hs : Admissible x s) (ht : Admissible x t)
    (hle : evaluation H x s ≤ evaluation H x t) : s = t := by
  funext j
  apply closer_to_all (ht j)
  intro i
  obtain ⟨A,c,hc,he⟩ := hw j i
  have h : H A (pair x s) ≤ H A (pair x t) := hle A
  rw [he s hs, he t ht] at h
  exact (mul_le_mul_iff_right₀ hc).mp h

variable [Fintype I] [Nonempty I] [Countable J] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `represented` is supplied by the geodesic realization and convex hull
determination results. No tensor minimization statement is included. -/
structure FlatSystem (H : Prices U (I ⊕ J) E) (x : I → E)
    (extensions : Set (U → ℝ)) where
  interior_nonempty : (interior (hull x)).Nonempty
  homogeneous : Homogeneous H
  placed : ∀ z, Admissible x z → evaluation H x z ∈ extensions
  μ : Measure (Ambient E)
  positive : μ.IsOpenPosMeasure
  moment : Integrable (fun g => ‖g‖) μ
  represented : ∀ p ∈ extensions, ∃ (X : Type) (_ : MetricSpace X),
    Nonempty (Realization μ x H p X)

theorem dominated_by_placement (D : FlatSystem H x extensions)
    {p : U → ℝ} (hp : p ∈ extensions) :
    ∃ z, Admissible x z ∧ evaluation H x z ≤ p := by
  obtain ⟨X,m,⟨R⟩⟩ := D.represented p hp
  have : D.μ.IsOpenPosMeasure := D.positive
  exact simultaneous_domination D.moment D.interior_nonempty D.homogeneous R

theorem minimal_iff_placement (D : FlatSystem H x extensions)
    (hw : WireTests H x) (p : U → ℝ) :
    Minimal (· ∈ extensions) p ↔ ∃ z, Admissible x z ∧ evaluation H x z = p := by
  constructor
  · intro h
    obtain ⟨z,hz,hle⟩ := dominated_by_placement D h.1
    exact ⟨z,hz,le_antisymm hle (h.2 (D.placed z hz) hle)⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨D.placed z hz, ?_⟩
    intro q hq hle
    obtain ⟨y,hy,h⟩ := dominated_by_placement D hq
    have e := placement_rigid hw hy hz (h.trans hle)
    exact e ▸ h

/-- Specialize this input to MM Theorem 5.1, with the trivial valuation.
The parameter `β` can be supplied over any coefficient field. -/
def ExactExtension (extensions : Set (U → ℝ)) (β : U → ℝ) : Prop :=
  ∀ A, IsLeast ((fun p : U → ℝ => p A) '' extensions) (β A)

theorem assisted_minimum (D : FlatSystem H x extensions)
    {β : U → ℝ} (he : ExactExtension extensions β) (A : U) :
    IsLeast ((fun z => H A (pair x z)) '' {z | Admissible x z}) (β A) := by
  have lower (z : J → E) (hz : Admissible x z) : β A ≤ H A (pair x z) :=
    (he A).2 ⟨_,D.placed z hz,rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨p,hp,h⟩ := (he A).1
    obtain ⟨z,hz,hz'⟩ := dominated_by_placement D hp
    exact ⟨z,hz,le_antisymm ((hz' A).trans_eq h) (lower z hz)⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact lower z hz

end PhasePrices.Hull
