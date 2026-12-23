import CutOverlaps.HistoryDiskBackward

/-! One actual pair of reports yields a polynomial edge at
the chosen marker, including the high coefficient estimate. -/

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

def mark (p : Ground F K D I V i q) (w : List A) : Direct.MarkerChart I :=
  Direct.restrict (Direct.wordChart F w) p.base.base

variable {J d L : ℕ} {h ρ t : ℝ}

theorem link {T : ℂ → ℂ} {u v : List A} (len : w.length = J)
    (pd : 0 < d) (hd : d ≤ L)
    (room : ‖q^n‖*p.C < r) (small : max δ (weight L r p.C*‖q^n‖) ≤ ρ)
    (high : weight L r p.C*‖q^n‖^d ≤ h)
    (near : polyLoss L r p.C*‖q^n‖^L+ε < p.reach J)
    (fee : p.fee J*(polyLoss L r p.C*‖q^n‖^L+ε) ≤ t)
    (tr : Transition T (W (w ++ u)) (W (w ++ v)) (q^n) I r p.C δ ε) :
    Circle.Link (p.mark w) d L ρ h t
      (W (u ++ List.replicate n i)) (W (v ++ List.replicate n i)) := by
  have unit : ‖q^n‖ ≤ 1 := by rw [norm_pow];exact pow_le_one₀ p.base.pos.le p.base.small.le
  have pg := p.power_pos n
  refine ⟨correction L T (q^n),(tr.small pg unit L).trans small,?_,?_⟩
  · intro j hj
    exact (tr.reg.high pg unit (by omega) (Nat.le_of_lt_succ j.isLt) hj).trans high
  intro z hz
  rw [p.push_back _ _ hz,p.push_back _ _ hz]
  let x := W (w ++ u) (q^n*z)
  let y := W v (q^n*z)
  have hy : y ∈ I := p.stays v (p.dilate n hz)
  have bx : ‖x‖ ≤ p.C := p.boundI (p.stays (w ++ u) (p.dilate n hz))
  have err := tr.reg.residual (pd.trans_le hd) pg room bx
  have right := tr.near z hz
  rw [word_append φ w v,Function.comp_apply] at right
  let a := x + ∑ j, correction L T (q^n) j * x^j.val
  have gap : ‖a-W w y‖ ≤ polyLoss L r p.C*‖q^n‖^L+ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (T (q^n*x)/q^n) _).trans (add_le_add err right)
  have back := (p.backward len hy near gap).trans fee
  unfold a x at back
  rw [word_append φ w u,Function.comp_apply] at back
  exact back


end Ground

end CutOverlaps.History.Disks
