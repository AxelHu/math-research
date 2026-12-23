import CutOverlaps.HistoryDiskRate

/-! Scale the difference by the larger derivative. A report at
one point furnishes an absolute bound for this normalization on
the entire enlargement. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

namespace Ground
variable (p : Ground F K D I V i q)
include p

open Angles

def normalizedDiff (f g : ℂ → ℂ) (M : ℝ) (x : ℂ) := (f x - g x) / M

omit p in
theorem read_diff (pm : 0 < M) :
    ‖normalizedDiff f g M z‖ ≤ ε ↔ dist (f z) (g z) ≤ ε*M := by
  rw [normalizedDiff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pm,←dist_eq_norm,
    div_le_iff₀ pm]

def pairSize (φ : A → ℂ → ℂ) (w v : List A) :=
  max ‖deriv (RealMultipliers.word φ w) 0‖ ‖deriv (RealMultipliers.word φ v) 0‖

theorem size_pos (w v : List A) : 0 < pairSize φ w v :=
  (p.large w p.center).trans_le (le_max_left _ _)

def errorMap (φ : A → ℂ → ℂ) (w v : List A) :=
  normalizedDiff (RealMultipliers.word φ w) (RealMultipliers.word φ v) (pairSize φ w v)

theorem error_regular (w v : List A) : AnalyticOnNhd ℂ (errorMap φ w v) V :=
  fun _ hz => ((F.hol w _ (p.base.inside hz)).sub (F.hol v _ (p.base.inside hz))).div
    analyticAt_const (Complex.ofReal_ne_zero.mpr (p.size_pos w v).ne')

theorem amplitude (w v : List A) (ha : a ∈ V) (hz : z ∈ V)
    (anchor : ‖errorMap φ w v a‖ ≤ 1) :
    ‖errorMap φ w v z‖ ≤ 1 + 4*p.data.maximum^2*p.C := by
  let M := pairSize φ w v
  have D : dist z a ≤ 2*p.C := by
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (p.boundV hz) (p.boundV ha))
  have bound : ∀ u : List A, ‖deriv (RealMultipliers.word φ u) 0‖ ≤ M →
      dist (RealMultipliers.word φ u z) (RealMultipliers.word φ u a) ≤
        p.data.maximum^2*M*(2*p.C) := by
    intro u hu
    refine (p.on_zero u ha hz).1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) D dist_nonneg
      (mul_nonneg (sq_nonneg _) (p.size_pos w v).le)
  rw [errorMap,read_diff (p.size_pos w v)] at anchor ⊢
  have d := dist_triangle (RealMultipliers.word φ w z) (RealMultipliers.word φ w a)
    (RealMultipliers.word φ v z)
  have d' := dist_triangle (RealMultipliers.word φ w a) (RealMultipliers.word φ v a)
    (RealMultipliers.word φ v z)
  rw [dist_comm (RealMultipliers.word φ v a)] at d'
  exact (d.trans (add_le_add (bound w (le_max_left _ _))
    (d'.trans (add_le_add anchor (bound v (le_max_right _ _)))))).trans_eq (by unfold M; ring)


end Ground

end CutOverlaps.History.Disks
