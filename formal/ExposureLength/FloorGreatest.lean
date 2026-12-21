import ExposureLength.FloorFinite
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A single ordinary minorant controls all of them when the space
of bounded normals has dimension at most one. -/

noncomputable section

namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {R : E → ℝ}
    {g h : E →ₗ[ℝ] ℝ}

/-- Vanishing of every two by two evaluation determinant. -/
theorem Minorant.cross_eq (hg : Minorant K R g) (hh : Minorant K R h)
    (hn : finrank ℝ (controlledNormals K R) ≤ 1) (x y : E) :
    g x * h y = g y * h x := by
  letI : Module.Free ℝ ↥(controlledNormals K R) :=
    Module.Free.of_divisionRing ℝ ↥(controlledNormals K R)
  obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℝ) (V := ↥(controlledNormals K R))).mp hn
  obtain ⟨a, ha⟩ := hv ⟨g, hg.controlled⟩
  obtain ⟨b, hb⟩ := hv ⟨h, hh.controlled⟩
  have ea : a • v.val = g := congrArg Subtype.val ha
  have eb : b • v.val = h := congrArg Subtype.val hb
  rw [← ea, ← eb]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ac_rfl

omit [FiniteDimensional ℝ E] in
/-- The largest feasible multiple exists even when the cone is unbounded. -/
theorem Minorant.max_scale (hg : Minorant K R g) {x : E} (hx : x ∈ K)
    (hp : 0 < g x) :
    ∃ a : ℝ, Minorant K R (a • g) ∧
      ∀ b : ℝ, Minorant K R (b • g) → b ≤ a := by
  let A := {b : ℝ | Minorant K R (b • g)}
  have h1 : (1 : ℝ) ∈ A := by
    change Minorant K R ((1 : ℝ) • g)
    simpa using hg
  have hA : A.Nonempty := ⟨1, h1⟩
  have bound : ∀ y ∈ K, 0 < g y → R y / g y ∈ upperBounds A := by
    intro y hy hpos b hb
    apply (le_div_iff₀ hpos).mpr
    have he : Minorant K R (b • g) := hb
    exact (he y hy).2
  have hb : BddAbove A := ⟨_, bound x hx hp⟩
  refine ⟨sSup A, ?_, fun _ hm => le_csSup hb hm⟩
  intro y hy
  have ha := hg y hy
  have hs : 0 ≤ sSup A := zero_le_one.trans (le_csSup hb h1)
  change 0 ≤ sSup A * g y ∧ sSup A * g y ≤ R y
  refine ⟨mul_nonneg hs ha.1, ?_⟩
  rcases ha.1.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero]
    exact ha.1.trans ha.2
  exact (le_div_iff₀ hpos).mp (csSup_le hA (bound y hy hpos))

/-- All nonnegative minorants admit a greatest element on the cone. -/
theorem greatest_minorant (hr : ∀ x ∈ K, 0 ≤ R x)
    (hn : finrank ℝ (controlledNormals K R) ≤ 1) :
    ∃ g, Minorant K R g ∧ ∀ h, Minorant K R h → ∀ y ∈ K, h y ≤ g y := by
  by_cases he : ∃ g, Minorant K R g ∧ ∃ x ∈ K, 0 < g x
  · obtain ⟨g, hg, x, hx, hp⟩ := he
    obtain ⟨a, ha, hmax⟩ := hg.max_scale hx hp
    refine ⟨a • g, ha, ?_⟩
    intro h hh
    have ratio (y : E) : (h x / g x) * g y = h y := by
      rw [div_mul_eq_mul_div, div_eq_iff hp.ne', mul_comm, hg.cross_eq hh hn,
        mul_comm (g x)]
    have hd : Minorant K R ((h x / g x) • g) := by
      intro y hy
      change 0 ≤ (h x / g x) * g y ∧ (h x / g x) * g y ≤ R y
      rw [ratio]
      exact hh y hy
    intro y hy
    calc
      h y = (h x / g x) * g y := (ratio y).symm
      _ ≤ a * g y := mul_le_mul_of_nonneg_right (hmax _ hd) (hg y hy).1
      _ = (a • g) y := rfl
  refine ⟨0, fun x hx => ⟨le_rfl, hr x hx⟩, ?_⟩
  intro h hh y hy
  exact le_of_not_gt fun hp => he ⟨h, hh, y, hy, hp⟩

/-- The one-minorant budget works for every ordinary minorant simultaneously. -/
theorem simultaneous_delete {ι : Type*} [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ}
    (hk : ConeHyp K) (hm : MaximumOn K F R) (hr : ∀ x ∈ K, 0 ≤ R x)
    (hn : finrank ℝ (controlledNormals K R) ≤ 1) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧
      Cost K R 1 s.card ∧ ∀ g, Minorant K R g → Minorant K V g := by
  obtain ⟨g, hg, hmax⟩ := greatest_minorant hr hn
  obtain ⟨s, V, hV, hc, hkeep⟩ :=
    finite_delete (G := fun _ : Unit => g) hk hm hr (fun _ => hg)
  rw [Fintype.card_unit] at hc
  refine ⟨s, V, hV, hc, ?_⟩
  intro h hh y hy
  exact ⟨(hh y hy).1, (hmax h hh y hy).trans (hkeep () y hy).2⟩

end TangentChains.Minorants
