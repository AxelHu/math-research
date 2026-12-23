import CutOverlaps.HistoryDiskCoeff
import CutOverlaps.HistoryCircleDecoder

/-! A common inverse neighborhood and a single error factor
work for every marker of a given length. -/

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

local notation "W" => RealMultipliers.word φ
variable {δ : ℝ} {x y γ : ℂ}

def reach (p : Ground F K D I V i q) (n : ℕ) :=
  period (p.P*n) * p.h / p.data.maximum / 2

def fee (p : Ground F K D I V i q) (n : ℕ) :=
  p.data.maximum / period (p.P*n)

theorem available (n : ℕ) : 0 < p.reach n ∧ 0 < p.fee n := by
  have hp := p.pos
  have pos := period_pos (p.P*n)
  have pm := zero_lt_one.trans_le p.data.large
  unfold reach fee
  constructor <;> positivity

theorem backward (hw : w.length = n) (hy : y ∈ I) (size : ε < p.reach n)
    (gap : ‖x-W w y‖ ≤ ε) :
    ‖Function.invFunOn (W w) Ω x-y‖ ≤ p.fee n*ε := by
  have d := (p.slope w (p.base.sys.sub hy)).1
  rw [hw] at d
  have pm := zero_lt_one.trans_le p.data.large
  have pos := p.pos
  have inside : x ∈ ball (W w y) (‖deriv (W w) y‖ * p.h / p.data.maximum / 2) := by
    rw [mem_ball,dist_eq_norm]
    refine (gap.trans_lt size).trans_le ?_
    unfold reach
    gcongr
  obtain ⟨z,hz,eq⟩ := p.image w p.pos (p.margin _ hy) inside
  have sub := p.margin _ hy hz
  have chart := OpenFamily.chart F.op (F.hol w) (Sets.injective_word F w)
  rw [←eq,chart.left (p.base.inside sub),←dist_eq_norm,fee,div_mul_eq_mul_div,
    le_div_iff₀ (period_pos _),mul_comm]
  have lip := (p.lipschitz w (p.base.sys.sub hy) sub).2
  rw [eq,dist_eq_norm x] at lip
  exact (mul_le_mul_of_nonneg_right d dist_nonneg).trans
    (lip.trans (mul_le_mul_of_nonneg_left gap pm.le))

theorem push_back (u : List A) (n : ℕ) (hz : z ∈ I) :
    W (u ++ List.replicate n i) z = W u (q^n*z) := by
  rw [word_append,Function.comp_apply,p.anchor _ (p.base.base hz)]


end Ground

end CutOverlaps.History.Disks
