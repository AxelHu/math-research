import CutOverlaps.HistoryDiskChain

/-! Comparing the two exterior maps after the relative suffix
test. No bound for their lengths or the ratio of their scales
enters the conclusion. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

structure Matched (f g u v : ℂ → ℂ) (γ : ℂ) (I : Set ℂ) (δ ε : ℝ) : Prop where
  points : ‖u 0-v 0‖ ≤ δ
  derivatives : ‖deriv f (γ*u 0)-deriv g (γ*v 0)‖ ≤ 5*δ*‖deriv g (γ*v 0)‖
  output : ∀ z ∈ I, dist (f (γ*u (γ*z))) (g (γ*v (γ*z))) ≤
    2*ε*‖deriv g (γ*v 0)‖*‖γ‖

namespace Ground
variable (p : Ground F K D I V i q)
include p

local notation "W" => RealMultipliers.word φ
variable {δ : ℝ} {x y γ : ℂ}

theorem compare (a b u v : List A) (n : ℕ)
    (pos : 0 < δ) (small : δ ≤ 1/2) (nn : 0 ≤ ε) (pay : 2*ε/p.h ≤ δ*‖q^n‖)
    (tag : Tagged (W u) (W v) δ)
    (test : let s := List.replicate n i
            let w := a ++ (s ++ u)
            let t := b ++ (s ++ v)
            Close φ I (w ++ s) (t ++ s) (ε * pairSize φ w t)) :
    Matched (W a) (W b) (W u) (W v) (q^n) I δ ε := by
  let s := List.replicate n i
  let w := a ++ (s ++ u)
  let t := b ++ (s ++ v)
  have rel := p.difference w t n pay test
  have mx : pairSize φ w t ≤ 2*‖deriv (W t) 0‖ := rel_max small rel
  refine ⟨tag.1,?_,?_⟩
  · unfold pairSize at rel
    dsimp only [w,t,s] at rel
    rw [p.pushed_deriv,p.pushed_deriv] at rel
    exact outer_derivatives pos small (p.power_pos n) (p.large u p.center) tag.2 rel
  intro z hz
  have bound := (test z hz).trans (mul_le_mul_of_nonneg_left mx nn)
  rw [word_append φ w s,word_append φ t s,Function.comp_apply,Function.comp_apply,
    p.anchor _ (p.base.base hz)] at bound
  dsimp only [w,t,s] at bound
  rw [p.pushed _ _ _ (p.base.base (p.dilate _ hz)),p.pushed _ _ _ (p.base.base (p.dilate _ hz)),
    p.pushed_deriv,norm_mul,norm_mul] at bound
  refine bound.trans ?_
  have sy := (p.slope v p.center).2
  calc
    _ ≤ ε*(2*(‖deriv (W b) (q^n*W v 0)‖*(‖q^n‖*1))) := by gcongr
    _ = _ := by ring

theorem initial {a b u v : List A}
    (h : Matched (W a) (W b) (W u) (W v) γ I δ ε) :
    dist (W a (γ*W u 0)) (W b (γ*W v 0)) ≤ 2*ε*‖deriv (W b) (γ*W v 0)‖*‖γ‖ := by
  simpa only [mul_zero] using h.output 0 p.origin

end Ground

end CutOverlaps.History.Disks
