import CutOverlaps.HistoryDiskRelative

/-! Two exact chain rules on the actual words, followed by the
relative derivative comparison on the disk at the fixed point. -/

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

theorem dilate (n : ℕ) (hz : z ∈ I) : q^n*z ∈ I := by
  rw [←p.anchor n (p.base.base hz)]
  exact p.stays _ hz

theorem power_pos (n : ℕ) : 0 < ‖q^n‖ := by
  rw [norm_pow]
  exact pow_pos p.base.pos n

theorem pushed (a u : List A) (n : ℕ) (hz : z ∈ Ω) :
    W (a ++ (List.replicate n i ++ u)) z = W a (q^n * W u z) := by
  rw [word_append,word_append,Function.comp_apply,Function.comp_apply,p.anchor _ (F.maps u hz)]

theorem pushed_deriv (a u : List A) (n : ℕ) :
    deriv (W (a ++ (List.replicate n i ++ u))) 0 =
      deriv (W a) (q^n * W u 0) * (q^n * deriv (W u) 0) := by
  have e : W (a ++ (List.replicate n i ++ u)) =ᶠ[𝓝 0] W a ∘ (fun z => q^n * W u z) := by
    filter_upwards [F.op.mem_nhds (p.base.base p.origin)] with z hz
    exact p.pushed a u n hz
  rw [e.deriv_eq]
  have du := (F.hol u 0 (p.base.base p.origin)).differentiableAt.hasDerivAt
  have da := (F.hol a _ (p.base.base (p.dilate n (p.stays u p.origin)))).differentiableAt
  exact (HasDerivAt.comp (h₂ := W a) (h := fun z => q^n * W u z)
    0 da.hasDerivAt (du.const_mul (q^n))).deriv

theorem difference (w v : List A) (n : ℕ) (pay : 2*ε/p.h ≤ δ*‖q^n‖)
    (test : Close φ I (w ++ List.replicate n i) (v ++ List.replicate n i)
      (ε * pairSize φ w v)) :
    ‖deriv (W w) 0 - deriv (W v) 0‖ ≤ δ * pairSize φ w v := by
  have h0 := p.base.base p.origin
  refine derivative_close (p.power_pos n) pay (F.hol w 0 h0).differentiableAt
    (F.hol v 0 h0).differentiableAt ⟨p.pos,?_,?_⟩
  · intro z hz
    have inside := p.base.base (p.dilate n (p.room (ball_subset_closedBall hz)))
    have d (w : List A) : DifferentiableAt ℂ (fun z => W w (q^n*z)) z :=
      (F.hol w _ inside).differentiableAt.comp z
        (differentiableAt_const (q^n) |>.mul differentiableAt_id)
    exact ((d w).sub (d v)).differentiableWithinAt
  intro z hz
  have inz := p.room (ball_subset_closedBall hz)
  have out := test z inz
  rw [word_append,word_append,Function.comp_apply,Function.comp_apply,
    p.anchor _ (p.base.base inz),dist_eq_norm] at out
  exact out


end Ground

end CutOverlaps.History.Disks
