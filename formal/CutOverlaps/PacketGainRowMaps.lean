import CutOverlaps.PacketGainRowTrack

/-! Deterministic prefix and suffix identities. Inverse costs can
be supplied at the level of a single packet, while the forward
comparison uses only contraction. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

namespace Source
open Components TestGeometry

def Inverse (r : ℕ) : Prop :=
  ∀ a, ∀ x ∈ Line.segment, ∀ y ∈ Line.segment,
    dist x y ≤ (2:ℝ)^r * dist (q.f a x) (q.f a y)

def Uniform (F : Cells (Path q.A)) (k : ℕ) (ρ : ℝ) : Prop :=
  ∀ x y, y ∈ F.atPoint x → ∀ z ∈ Line.segment,
    dist (composeMaps q.f k x z) (composeMaps q.f k y z) ≤ ρ

theorem output_in (x : Path q.A) : q.output x ∈ Line.segment := by
  rw [output,point_eq q.model]
  exact q.model.coded x

theorem unroll (i : ℕ) (x : Path q.A) :
    q.output x = composeMaps q.f i x (q.output (shift i x)) := by
  rw [output,point_eq q.model,Function.comp_apply,Function.comp_apply,
    ← q.model.observation.word i x,q.model.system.value]

theorem weak (i : ℕ) (w : Path q.A) {x y : ℝ} (hx : x ∈ Line.segment) (hy : y ∈ Line.segment) :
    dist (composeMaps q.f i w x) (composeMaps q.f i w y) ≤ dist x y := by
  induction i generalizing x y with
  | zero => exact le_rfl
  | succ i ih =>
    have le := q.model.system.weak (w i) (q.model.system.sub (q.model.contains hx))
      (q.model.system.sub (q.model.contains hy))
    exact (ih (q.sys.forward (w i) hx) (q.sys.forward (w i) hy)).trans le

theorem backwards {r : ℕ} (bound : q.Inverse r) (i : ℕ) (w : Path q.A)
    {x y : ℝ} (hx : x ∈ Line.segment) (hy : y ∈ Line.segment) :
    dist x y ≤ (2:ℝ)^(r*i) * dist (composeMaps q.f i w x) (composeMaps q.f i w y) := by
  induction i generalizing x y with
  | zero => simp [composeMaps]
  | succ i ih =>
    rw [Nat.mul_succ,add_comm,pow_add,mul_assoc]
    exact (bound (w i) x hx y hy).trans (mul_le_mul_of_nonneg_left
      (ih (q.sys.forward (w i) hx) (q.sys.forward (w i) hy)) (by positivity))

theorem forward_prefix {i : ℕ} {x y : Path q.A} (same : y ∈ (words q.A i).atPoint x) :
    |q.output x - q.output y| ≤ |q.output (shift i x) - q.output (shift i y)| := by
  rw [← Real.dist_eq,← Real.dist_eq,q.unroll i x,q.unroll i y,
    maps_agree q.f i (x := y) (y := x) same]
  exact q.weak i x (q.output_in _) (q.output_in _)

theorem reverse_prefix {r i : ℕ} (bound : q.Inverse r) {x y : Path q.A}
    (same : y ∈ (words q.A i).atPoint x) :
    |q.output (shift i x) - q.output (shift i y)| ≤ (2:ℝ)^(r*i) * |q.output x - q.output y| := by
  rw [← Real.dist_eq,← Real.dist_eq,q.unroll i x,q.unroll i y,
    maps_agree q.f i (x := y) (y := x) same]
  exact q.backwards bound i x (q.output_in _) (q.output_in _)

end Source
end DistinctPressure.PacketGain
