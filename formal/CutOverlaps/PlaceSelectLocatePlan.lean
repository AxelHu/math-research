import CutOverlaps.PlaceSelectLocateScale

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ
variable {X : Type*} [Fintype X]
    {P : X → List A} {S : Set X} {x₀ : X}
    {lo hi N : ℕ} {ρ : ℝ}

def join (P : X → List A) (H : List A) (x : X) := P x ++ H

/-- What remains to check after excluding the exceptional prefixes.
The index x₀ fixes one common scale for the active set. -/
structure Ready (d : Disks.Ground F K D I V i q) (P : X → List A) (H : List A)
    (S : Set X) (x₀ : X) (C t ρ : ℝ) (lo hi N e : ℕ) : Prop where
  high : 2*d.data.maximum ≤ C
  small : period lo ≤ d.h
  live : x₀ ∈ S
  speed : ∀ x ∈ S, period e ≤ attr φ (join P H x)
  near : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ I, dist (run (P x) z) (run (P y) z) ≤ period e * period lo
  pairs : ∀ x y, Pair φ I (P x) (P y) H hi C (period e*mesh X hi) t
  price : (2*Fintype.card X)*C*ρ ≤ period e*period hi*period N

namespace Ready
variable {d} (w : Ready d P H S x₀ C t ρ lo hi N e)

include w in
theorem pos : 0 < attr φ (join P H x₀) :=
  (period_pos _).trans_le (w.speed _ w.live)

include w in
theorem scale (x y : X) : dist (run (P y) (run H 0)) (run (P x) (run H 0)) =
    attr φ (join P H x₀) *
      dist (Lens.point (φ := φ) (join P H) (attr φ (join P H x₀)) x)
        (Lens.point (φ := φ) (join P H) (attr φ (join P H x₀)) y) := by
  simpa only [join,RealMultipliers.word_append,Function.comp_apply] using
    Lens.point_gap (φ := φ) (join P H) x y w.pos

variable [Nonempty X]

def plan : Lens.Family φ I S C 4 ρ lo hi N where
  maps := join P H
  norm := attr φ (join P H x₀)
  positive := w.pos
  slope x hx y hy := by
    apply slope d w.high (w.speed x hx) (w.speed _ w.live) _ hy
    intro z hz
    simp only [join,RealMultipliers.word_append,Function.comp_apply]
    exact (w.near x hx _ w.live _ (d.stays H hz)).trans
      (mul_le_mul_of_nonneg_left w.small (period_pos e).le)
  narrow := by
    intro x hx y hy
    apply (mul_le_mul_iff_right₀ w.pos).mp
    rw [← w.scale]
    exact (w.near y hy x hx _ (d.stays H d.origin)).trans
      (mul_le_mul_of_nonneg_right (w.speed _ w.live) (period_pos _).le)
  accuracy := w.price.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (w.speed _ w.live) (period_pos _).le) (period_pos _).le)
  localized x _ y _ gap := by
    apply (w.pairs y x).read
    rw [w.scale]
    exact mul_le_mul (w.speed _ w.live) gap (mesh_pos _).le w.pos.le

theorem resolve (x y : X)
    (near : dist (Lens.point (φ := φ) w.plan.maps w.plan.norm x)
      (Lens.point (φ := φ) w.plan.maps w.plan.norm y) ≤ tolerance hi) :
    ∀ z ∈ I, dist (run (P x) z) (run (P y) z) ≤ t := by
  apply (w.pairs x y).resolve
  rw [dist_comm,w.scale]
  exact (mul_le_mul_of_nonneg_left near w.pos.le).trans
    (mul_le_of_le_one_left (period_pos _).le (attr_top d _))

end Ready
end Locate

end CutOverlaps.History.Sets
