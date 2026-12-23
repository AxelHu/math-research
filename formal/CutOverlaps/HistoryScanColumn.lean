import CutOverlaps.HistoryScanJourney

/-! A column is a short vector field, one real coefficient,
and a possible offset from a preceding column. All parameters
are controlled on the observation neighbourhood only. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components


namespace Walk
open scoped BigOperators

variable {M : ℕ} {s r C ε : ℝ} {g : ℂ → ℝ}

variable {I K : Set ℂ} {w b : ℂ → ℂ} {c : ℂ → ℝ} {x y a : ℂ} {k : ℕ}

structure Column (I : Set ℂ) (M : ℕ) (r ε : ℝ) (w : ℂ → ℂ) (c : ℂ → ℝ) (b : ℂ → ℂ) : Prop where
  small : r ≤ 1
  pos : 0 ≤ ε
  step : ∀ x ∈ I, ‖w x‖ ≤ ε*r
  direction : ∀ x ∈ I, ∀ y ∈ I, dist (w x) (w y) ≤ M*r*dist x y
  bound : ∀ x ∈ I, |c x| ≤ M
  rate : ∀ x ∈ I, ∀ y ∈ I, |c x - c y| ≤ M*dist x y
  speed : ∀ x ∈ I, ∀ y ∈ I, dist (b x) (b y) ≤ 2*(M:ℝ)^2*r*dist x y

def line (M : ℕ) (w b : ℂ → ℂ) (k : ℕ) (x a : ℂ) :=
  point M k (x+b x) (w x) + a

def value (M : ℕ) (w : ℂ → ℂ) (c : ℂ → ℝ) (b : ℂ → ℂ) (g : ℂ → ℝ) (x a : ℂ) :=
  ∑ k ∈ Finset.range (2*M), weight M k (c x) * g (line M w b k x a)

theorem value_bound (t : Test r g) (M : ℕ) (x a : ℂ) :
    |value M w c b g x a| ≤ 2*(M:ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (k : ℕ) (_ : k ∈ Finset.range (2*M)) :
      |weight M k (c x) * g (line M w b k x a)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (t.bound _).1]
    exact (mul_le_of_le_one_left (t.bound _).1 (weight_bound _ _ _)).trans (t.bound _).2
  simpa using Finset.sum_le_sum h

theorem value_jump (M : ℕ) (g : ℂ → ℝ) (x : ℂ) :
    value M w c b g x (w x) - value M w c b g x 0 = journey M g (x+b x) (w x) (c x) := by
  simp only [value,line,add_zero,←Finset.sum_sub_distrib,←mul_sub,journey]

variable (u : Column I M r ε w c b)
include u

theorem Column.line (hx : x ∈ I) (hy : y ∈ I) (hk : k < 2*M) (a : ℂ) :
    dist (Walk.line M w b k y 0) (Walk.line M w b k x a) ≤
      dist y (x+a) + 3*(M:ℝ)^2*r*dist y x := by
  have le : (k:ℝ) < 2*M := by exact_mod_cast hk
  have h : |(k:ℝ)-M| ≤ M := abs_le.mpr
    ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) k],by linarith only [le]⟩
  let j : ℂ := ((k:ℝ)-M:ℝ)
  have d : dist (j*w y) (j*w x) ≤ (M:ℝ)^2*r*dist y x := by
    rw [dist_eq_norm,←mul_sub,norm_mul,←dist_eq_norm]
    have hn : ‖j‖ ≤ M := by rwa [Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hn (u.direction y hy x hx) dist_nonneg (Nat.cast_nonneg _)).trans_eq
      (by ring)
  have e : Walk.line M w b k x a = (x+a+b x) + j*w x := by
    unfold Walk.line point j; abel
  rw [e,Walk.line,add_zero,point]
  exact (dist_add_add_le _ _ _ _).trans ((add_le_add
    ((dist_add_add_le _ _ _ _).trans (add_le_add le_rfl (u.speed y hy x hx))) d).trans_eq
      (by ring))

end Walk

end CutOverlaps.History.Sets.Scan
