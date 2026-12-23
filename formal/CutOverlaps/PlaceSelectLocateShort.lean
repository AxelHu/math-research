import CutOverlaps.PlaceSelectLocateSingle

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

/-- Two radii fit inside the exceptional-zone margin. A full
Cauchy disk around every point of the smaller disk then fits too. -/
structure Fits (k v : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  inner : 2*R ≤ period v
  charge : 24*(k:ℝ)*R ≤ period v

theorem Fits.mono (s : Fits l v R) (h : k ≤ l) : Fits k v R :=
  ⟨s.pos,s.inner,(show 24*(k:ℝ)*R ≤ 24*l*R by have := s.pos; gcongr).trans s.charge⟩

theorem Trace.spread (s : Trace f x v k) (fit : Fits k v R)
    (hy : dist y x ≤ 2*R) : Probe.comparable 2 ‖f y‖ ‖f x‖ := by
  have near := hy.trans fit.inner
  have self : dist x x ≤ period v := by rw [dist_self]; exact (period_pos _).le
  have room : 12*(k:ℝ)*dist y x ≤ period v := by
    have le := mul_le_mul_of_nonneg_left hy (show 0 ≤ 12*(k:ℝ) by positivity)
    linarith only [le,fit.charge]
  exact ⟨s.close _ _ near self room,s.close _ _ self near (by rwa [dist_comm])⟩

theorem Trace.relative (s : Trace f x v k) (fit : Fits k v R)
    (hy : dist y x ≤ R) (hz : dist z x ≤ R) (d : dist y z ≤ R*t) (pt : 0 ≤ t) :
    ‖f y-f z‖ ≤ 4*t*‖f y‖ := by
  have step := inner fit.pos (s.smooth.mono (closedBall_subset_closedBall fit.inner))
    (fun u hu => (s.spread fit (mem_closedBall.mp hu)).1) hy hz
  have pos := fit.pos
  have le := (s.spread fit (hy.trans (by linarith only [pos]))).2
  calc
    _ ≤ (2*‖f x‖/R)*(R*t) := step.trans (mul_le_mul_of_nonneg_left d (by positivity))
    _ = (2*t)*‖f x‖ := by field_simp
    _ ≤ (2*t)*(2*‖f y‖) := mul_le_mul_of_nonneg_left le (by positivity)
    _ = _ := by ring

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {q : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i q)
    {U W H : List A}

local notation "run" => RealMultipliers.word φ

def weight := d.C * d.data.maximum^2

def size (H : List A) := weight d * ‖deriv (run H) 0‖

theorem weight_pos : 0 < weight d :=
  mul_pos (one_pos.trans_le d.one) (pow_pos (one_pos.trans_le d.data.large) _)

theorem size_pos (H : List A) : 0 < size d H :=
  mul_pos (weight_pos d) (d.large _ (d.base.sys.sub d.origin))

theorem short (H : List A) (hy : y ∈ I) (hz : z ∈ I) :
    dist (run H y) (run H z) ≤ size d H * dist y z := by
  refine (d.lipschitz H (d.base.sys.sub hz) (d.base.sys.sub hy)).1.trans ?_
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  calc
    _ ≤ d.data.maximum * (d.data.maximum * ‖deriv (run H) 0‖) :=
      mul_le_mul_of_nonneg_left
        (d.derivatives H (d.base.sys.sub d.origin) (d.base.sys.sub hz)).upper
        (zero_le_one.trans d.data.large)
    _ = d.data.maximum^2*‖deriv (run H) 0‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) d.one) (norm_nonneg _)

theorem center (H : List A) (hy : y ∈ I) :
    dist (run H y) (run H 0) ≤ size d H := by
  have step := (d.lipschitz H (d.base.sys.sub d.origin) (d.base.sys.sub hy)).1
  rw [dist_zero_right] at step
  have live := zero_le_one.trans d.data.large
  calc
    _ ≤ d.data.maximum*‖deriv (run H) 0‖*d.C :=
      step.trans (mul_le_mul_of_nonneg_left (d.bound _ (d.base.base hy)) (by positivity))
    _ = d.C*d.data.maximum*‖deriv (run H) 0‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_self_pow₀ d.data.large (by norm_num : 2 ≠ 0))
        (zero_le_one.trans d.one)) (norm_nonneg _)

end Locate

end CutOverlaps.History.Sets
