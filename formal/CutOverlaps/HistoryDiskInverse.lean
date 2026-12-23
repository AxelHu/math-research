import CutOverlaps.HistoryDiskMatch

/-! The inverse transition is defined on one fixed disk, even
when the two exterior maps have arbitrarily small derivatives. -/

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

structure Room (p : Ground F K D I V i q) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ p.h
  fit : (4*p.data.maximum+1)*r < p.h / p.data.maximum / 2

theorem choose_room : ∃ r : ℝ, p.Room r := by
  have pm := zero_lt_one.trans_le p.data.large
  have pos := p.pos
  let t := p.h / p.data.maximum / 2 / (4*p.data.maximum+1)
  have pt : 0 < t := by unfold t; positivity
  refine ⟨min p.h (t/2),lt_min pos (half_pos pt),min_le_left _ _,?_⟩
  rw [mul_comm,←lt_div_iff₀ (by positivity : 0 < 4*p.data.maximum+1)]
  exact (min_le_right _ _).trans_lt (half_lt_self pt)

theorem inverse_on (hr : p.Room r) (a b : List A)
    (hx : x ∈ I) (hy : y ∈ I) (sx : ‖x‖ ≤ r)
    (der : ‖deriv (W a) x‖ ≤ 2*‖deriv (W b) y‖)
    (near : dist (W a x) (W b y) ≤ r*‖deriv (W b) y‖) :
    ∃ T : ℂ → ℂ, Bound T 0 r p.C ∧ MapsTo T (ball 0 r) V ∧
      EqOn ((W b) ∘ T) (W a) (ball 0 r) := by
  have pm := zero_lt_one.trans_le p.data.large
  have pb := p.large b (p.base.sys.sub hy)
  have sub : ball (0:ℂ) r ⊆ V :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall hr.small).trans
      (p.margin _ p.origin))
  have loc (z : ℂ) (hz : z ∈ ball (0:ℂ) r) :
      W a z ∈ W b '' V := by
    refine (image_mono (p.margin _ hy)) (p.image b p.pos (p.margin _ hy) ?_)
    apply mem_ball.mpr
    have dist' : dist z x ≤ 2*r := by
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (by simpa only [dist_zero_right] using (mem_ball.mp hz).le) sx)
    have first := (p.lipschitz a (p.base.sys.sub hx) (sub hz)).1
    refine (dist_triangle _ (W a x) _).trans_lt ?_
    calc
      _ ≤ p.data.maximum*(2*‖deriv (W b) y‖)*(2*r) + r*‖deriv (W b) y‖ := by
        exact add_le_add (first.trans (by gcongr)) near
      _ = ((4*p.data.maximum+1)*r)*‖deriv (W b) y‖ := by ring
      _ < (p.h / p.data.maximum / 2)*‖deriv (W b) y‖ :=
        mul_lt_mul_of_pos_right hr.fit pb
      _ = _ := by ring
  let T := Function.invFunOn (W b) Ω ∘ (W a)
  have chart := OpenFamily.chart F.op (F.hol b) (Sets.injective_word F b)
  have map : MapsTo T (ball 0 r) V := by
    intro z hz
    obtain ⟨u,hu,e⟩ := loc z hz
    change Function.invFunOn (W b) Ω (W a z) ∈ V
    rw [←e,chart.left (p.base.inside hu)]
    exact hu
  have inside (z : ℂ) (hz : z ∈ ball 0 r) := image_mono p.base.inside (loc z hz)
  refine ⟨T,⟨hr.pos,?_,fun _ hz => p.boundV (map hz)⟩,map,fun z hz => chart.right (inside z hz)⟩
  intro z hz
  exact ((chart.inv _ (inside z hz)).comp (F.hol a _ (p.base.inside (sub hz)))).differentiableAt.differentiableWithinAt


end Ground

end CutOverlaps.History.Disks
