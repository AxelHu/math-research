import CutOverlaps.PlaceSelectPulseCharge

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

variable {F : RealMultipliers.OpenFamily Ω q.map}

structure Separated (q : Frame A) (K : Set ℂ) (l : ℕ) : Prop where
  low : ∀ b, period l ≤ ‖Guard.lin q (List.ofFn (W b))‖
  apart : ∀ b b', b ≠ b' → ∀ x ∈ K, ∀ y ∈ K,
    period l ≤ dist (RealMultipliers.word q.map (List.ofFn (W b)) x)
      (RealMultipliers.word q.map (List.ofFn (W b')) y)

omit [NeZero n] in
theorem action (real : q.real) (w : Path A) (x : ℂ) :
    multiply (affine q.factor q.b) n w x =
      RealMultipliers.word q.map (List.ofFn (block 0 n w)) x := by
  induction n generalizing w x with
  | zero => simp [multiply,RealMultipliers.word]; rfl
  | succ n ih =>
    have be : (fun j : Fin n => block 0 (n+1) w j.succ) = block 0 n (shift 1 w) := by
      funext j
      simp [shift,block]
    have z : block 0 (n+1) w 0 = w 0 := by simp [block]
    rw [show n+1 = 1+n by omega,multiply_add,show 1+n = n+1 by omega,List.ofFn_succ,
      be,z]
    change q.factor (w 0) • multiply (affine q.factor q.b) n (shift 1 w) x + q.b (w 0) =
      q.a (w 0)*_ + _
    rw [Complex.real_smul,q.signed real,ih]

theorem apply_dist (q : Frame A) (w : List A) (x y : ℂ) :
    dist (RealMultipliers.word q.map w x) (RealMultipliers.word q.map w y) =
      ‖Guard.lin q w‖ * dist x y := by
  rw [Guard.affine,Guard.affine,dist_add_right,dist_eq_norm,←mul_sub,norm_mul,
    dist_eq_norm]

omit [NeZero n] in
theorem maps (c : Core F K) (real : q.real) (w : Path A) {x : ℂ} (hx : x ∈ K) (n : ℕ) :
    multiply (affine q.factor q.b) n w x ∈ K := by
  rw [action real]
  exact c.stable _ hx

theorem full (real : q.real) (w : Path B) (x : ℂ) (m : ℕ) :
    multiply (affine q.factor q.b) (n*(m+1)) (spell W w) x =
      RealMultipliers.word q.map (List.ofFn (W (w 0)))
        (multiply (affine q.factor q.b) (n*m) (spell W (shift 1 w)) x) := by
  rw [Nat.mul_succ,add_comm,multiply_add]
  change multiply (affine q.factor q.b) n (spell W w)
    (multiply (affine q.factor q.b) (n*m) (atTime W n w) x) = _
  rw [action real,first,next_word]

theorem block_ext {w v : Path B} (zero : w 0 = v 0)
    (right : block 0 m (shift 1 w) = block 0 m (shift 1 v)) :
    block 0 (m+1) w = block 0 (m+1) v := by
  funext j
  cases j using Fin.cases with
  | zero => simpa [block] using zero
  | succ i => simpa [block,shift] using congrFun right i

end Pulse
end Variation

end CutOverlaps.History.Sets
