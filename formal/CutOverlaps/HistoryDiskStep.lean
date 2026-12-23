import CutOverlaps.HistoryDiskResidue

/-! For the fixed markers and all large m choose one stamp
precision and one exponent for the relative comparison. -/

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

variable {d L s b m J E U : ℕ} {ρ : ℝ} {κ : ℕ → ℕ}

theorem step (growth : ∃ v : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ v*κ m)
    (pd : 0 < d) (hd : d ≤ L) (pr : 0 < ρ)
    (early : ∀ᶠ m : ℕ in atTop, ‖q^(κ m)‖^d ≤ period ((E+1)*m))
    (late : ∀ᶠ m : ℕ in atTop, ‖q^(κ m)‖^L ≤ period ((U+1)*m))
    (b J : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℕ, ∀ᶠ m : ℕ in atTop, κ m ≤ b*m →
      ∀ w a a' u v : List A, w.length = J →
        Tagged (W (w ++ u)) (W (w ++ v)) δ →
        let s := List.replicate (κ m) i
        let x := a ++ (s ++ (w ++ u))
        let y := a' ++ (s ++ (w ++ v))
        Close φ I (x ++ s) (y ++ s) (period (T*m)*pairSize φ x y) →
        Circle.Link (p.mark w) d L ρ (period (E*m)) (period (U*m))
          (W (u ++ s)) (W (v ++ s)) := by
  obtain ⟨r,room⟩ := p.choose_room
  obtain ⟨δ,pos,tiny,small,enough⟩ := p.choose_tag room pr
  obtain ⟨T,big,pay⟩ := p.derivative_fee b U pos
  have tend := p.shrink growth
  refine ⟨δ,pos,T,?_⟩
  filter_upwards [pay,p.residue room J late big,p.tail r L early,
    scalar_decay _ tend p.C pos,scalar_decay _ tend (weight L r p.C) pr,
    (Jet.decay T (by omega)).eventually (gt_mem_nhds pos)] with m cost result high short cap err
  intro length w a a' u v len tag s x y test
  have sm : ‖q^(κ m)‖*p.C ≤ δ := by rw [mul_comm];exact short.le
  have hit := p.compare a a' (w ++ u) (w ++ v) (κ m) pos (by linarith) (period_pos _).le
    (cost _ length) tag test
  obtain ⟨G,h⟩ := p.produce room pos tiny small (period_pos _).le err.le sm hit
  have sub := sm.trans_lt (small.trans (half_lt_self room.pos))
  exact p.link len pd hd sub (max_le enough cap.le) high result.1 result.2 h


end Ground

end CutOverlaps.History.Disks
