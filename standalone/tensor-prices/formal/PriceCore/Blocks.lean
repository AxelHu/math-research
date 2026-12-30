module

public import PriceCore.Limits

/-! A common limit argument for repeated input blocks and for division by powers. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

/-- A tensor product of tests at indices i and j is allowed at index i+j.
    Taking k equal blocks gives equality for powers. -/
structure Blocks (S : Model T) (F : ℕ → T → ℝ) : Prop where
  norm (n : ℕ) : Slice S (F n)
  pair (i j : ℕ) (x y : T) : F (i + j) (x * y) ≤ F i x + F j y
  power (i k : ℕ) (x : T) : F (i * k) (x ^ k) = k * F i x

namespace Blocks
variable {F : ℕ → T → ℝ}

/-- Pointwise lower envelope of the normalized tests. -/
def envelope (F : ℕ → T → ℝ) (x : T) : ℝ := ⨅ i : ℕ, F i x

theorem bdd (h : Blocks S F) (x : T) : BddBelow (range (fun i => F i x)) := by
  refine ⟨S.lower x, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (h.norm i).bound x

theorem le (h : Blocks S F) (x : T) (i : ℕ) : envelope F x ≤ F i x :=
  ciInf_le (h.bdd x) i

theorem antitone (h : Blocks S F) (x : T) : Antitone (fun i => F i x) := by
  intro i j hij
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  simpa only [mul_one, (h.norm r).unit, add_zero] using h.pair i r x 1

theorem tendsto (h : Blocks S F) (x : T) :
    Tendsto (fun i => F i x) atTop (𝓝 (envelope F x)) :=
  tendsto_atTop_ciInf (h.antitone x) (h.bdd x)

theorem gauge (h : Blocks S F) : Gauge S (envelope F) := by
  have a := Slice.limit h.norm h.tendsto
  refine ⟨a.unit, ?_, a.mono, a.scale, a.tri⟩
  intro x y
  apply ge_of_tendsto ((h.tendsto x).add (h.tendsto y))
  exact Eventually.of_forall fun i => (h.le (x*y) (i+i)).trans (h.pair i i x y)

theorem stable (h : Blocks S F) : Stable (envelope F) := by
  intro x k
  by_cases hk : k = 0
  · simp [hk, h.gauge.unit]
  have cofinal : Tendsto (fun i => i * k) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hk)) tendsto_id
  apply tendsto_nhds_unique ((h.tendsto (x ^ k)).comp cofinal)
  exact ((h.tendsto x).const_mul (k : ℝ)).congr (fun i => (h.power i k x).symm)

end Blocks

end PhasePrices
