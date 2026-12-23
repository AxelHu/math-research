import CutOverlaps.HistoryDiskCenter

/-! The small analytic transition is obtained directly from
the tagged relative report for actual words. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

structure Transition (T u v : ℂ → ℂ) (γ : ℂ) (I : Set ℂ) (r C δ ε : ℝ) : Prop where
  reg : Bound T 0 r C
  zero : ‖T 0/γ‖ ≤ δ
  first : ‖deriv T 0-1‖ ≤ δ
  near : ∀ z ∈ I, ‖T (γ*u (γ*z))/γ-v (γ*z)‖ ≤ ε

namespace Ground
variable (p : Ground F K D I V i q)
include p

local notation "W" => RealMultipliers.word φ
variable {δ : ℝ} {x y γ : ℂ}

def rate (p : Ground F K D I V i q) (r : ℝ) :=
  baseRate r p.C p.drift (2*p.data.maximum^2)

theorem tiny (bd : ‖γ‖*p.C < r/2) (hz : z ∈ I) : ‖γ*z‖ < r/2 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (p.boundI hz) (norm_nonneg _)).trans_lt bd

theorem produce (hr : p.Room r) {a b u v : List A}
    (pos : 0 < δ) (sm : 5*δ ≤ 1) (pr : δ < r/2)
    (nn : 0 ≤ ε) (small : ε ≤ δ) (short : ‖q^n‖ * p.C ≤ δ)
    (h : Matched (W a) (W b) (W u) (W v) (q^n) I δ ε) :
    ∃ T, Transition T (W u) (W v) (q^n) I r p.C (p.rate r*δ) (2*p.data.maximum^2*ε) := by
  let γ := q^n
  let x := γ*W u 0
  let y := γ*W v 0
  have pg := p.power_pos n
  have unit : ‖γ‖ ≤ 1 := by
    rw [show γ = q^n by rfl,norm_pow]
    exact pow_le_one₀ p.base.pos.le p.base.small.le
  have hx := p.dilate n (p.stays u p.origin)
  have hy := p.dilate n (p.stays v p.origin)
  have sx : ‖x‖ ≤ δ := by
    rw [show x = γ*W u 0 by rfl,norm_mul]
    exact (mul_le_mul_of_nonneg_left (p.boundI (p.stays u p.origin)) pg.le).trans short
  have der : ‖deriv (W a) x‖ ≤ 2*‖deriv (W b) y‖ := by
    rw [two_mul]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
    exact h.derivatives.trans (mul_le_of_le_one_left (norm_nonneg _) sm)
  have near : dist (W a x) (W b y) ≤ r*‖deriv (W b) y‖ := by
    refine (p.initial h).trans ?_
    have er : 2*ε ≤ r := by linarith
    exact (mul_le_of_le_one_right (by positivity) unit).trans
      (mul_le_mul_of_nonneg_right er (norm_nonneg _))
  have room : ∀ z ∈ I, γ*z ∈ ball (0:ℂ) r := by
    intro z hz
    rw [mem_ball,dist_zero_right]
    exact (p.tiny (short.trans_lt pr) hz).trans (half_lt_self hr.pos)
  obtain ⟨T,reg,map,eq⟩ := p.inverse_on hr a b hx hy
    (sx.trans (by linarith)) der near
  have out (z : ℂ) (hz : z ∈ I) :
      dist (T (γ*W u (γ*z))) (γ*W v (γ*z)) ≤ 2*p.data.maximum^2*ε*‖γ‖ := by
    have inside := room _ (p.stays u (p.dilate n hz))
    have right := p.base.sys.sub (p.dilate n (p.stays v (p.dilate n hz)))
    rw [show 2*p.data.maximum^2*ε*‖γ‖ = p.data.maximum^2*(2*ε*‖γ‖) by ring]
    apply p.pull b (map inside) (p.base.sys.sub hy) right (by positivity)
    rw [show W b (T (γ*W u (γ*z))) = W a (γ*W u (γ*z)) from eq inside]
    exact (h.output z hz).trans_eq (by unfold γ; ring)
  have base : dist (T x) y ≤ 2*p.data.maximum^2*δ*‖γ‖ := by
    have init := out 0 p.origin
    rw [mul_zero] at init
    exact init.trans (by gcongr)
  have first := p.derivative_transition pos.le (p.base.sys.sub hy) (room _ (p.stays u p.origin))
    reg map eq (base.trans (mul_le_of_le_one_right (by positivity) unit)) h.derivatives
  rw [dist_eq_norm] at base
  obtain ⟨zero,one⟩ := reg.at_base pos pg (sx.trans_lt pr) sx
    (p.boundI (p.stays u p.origin)) h.points base first
  refine ⟨T,reg,zero,one,?_⟩
  intro z hz
  have ne := norm_pos_iff.mp pg
  rw [div_sub' ne,norm_div,div_le_iff₀ pg]
  simpa only [dist_eq_norm,γ] using out z hz


end Ground

end CutOverlaps.History.Disks
