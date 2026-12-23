import CutOverlaps.HistoryScanInterpolation

/-! Uniform geometric input to divided differences. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Newton
open Disks
variable {f B : ℂ → ℂ} {a u x y : ℂ} {R M C σ t L ε : ℝ} {d : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
local notation "W" => RealMultipliers.word φ
include g

def factor (g : Ground F K D I V i r) := g.data.maximum^2*(2*g.C)

theorem positive : 0 < factor g := by
  have := zero_lt_one.trans_le g.data.large
  have := zero_lt_one.trans_le g.one
  unfold factor
  positivity

theorem estimates (w : List A) :
    Geometry (W w) I (factor g) ‖deriv (W w) 0‖ := by
  have pos := g.large w g.center
  refine ⟨positive g,pos,?_,?_⟩
  · intro x hx y hy
    apply (g.on_zero w (g.base.sys.sub hy) (g.base.sys.sub hx)).1.trans
    have size : dist x y ≤ 2*g.C := by
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (g.boundI hx) (g.boundI hy))
    rw [factor,mul_right_comm _ (2*g.C)]
    exact mul_le_mul_of_nonneg_left size (by positivity)
  intro x hx y hy
  apply (g.on_zero w (g.base.sys.sub hy) (g.base.sys.sub hx)).1.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (by linarith only [g.one] : 1 ≤ 2*g.C)) pos.le

theorem close (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ w : List A, m ≤ w.length → tight (W w) I (W w 0) g.h d := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    g.data.small.1.le g.data.small.2).const_mul (factor g)
  rw [mul_zero] at h
  have pos := g.pos
  filter_upwards [h.eventually_lt_const (by positivity : 0 < g.h / 4^d / 4)] with m hm
  intro w long x hx
  exact ((estimates g w).size x hx 0 g.origin).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left ((shrink g w g.center).trans (pow_le_pow_of_le_one
      g.data.small.1.le g.data.small.2.le long)) (positive g).le) hm)

theorem separation {z : Fin d → ℂ} (inj : Function.Injective z) (live : ∀ j, z j ∈ I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : List A, ∀ j k, j ≠ k →
      ε*‖deriv (W w) 0‖ ≤ dist (W w (z j)) (W w (z k)) := by
  have ready : ∀ᶠ m : ℕ in atTop, ∀ j k, j ≠ k → period m ≤ dist (z j) (z k) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases jk : j = k
    · exact Eventually.of_forall fun _ bad => (bad jk).elim
    exact (Clock.period_small (dist_pos.mpr (inj.ne jk))).mono fun _ h _ => h
  obtain ⟨v,h⟩ := ready.exists
  have pos := zero_lt_one.trans_le g.data.large
  refine ⟨period v/g.data.maximum^2,div_pos (period_pos _) (by positivity),?_⟩
  intro w j k jk
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm,mul_comm _ (g.data.maximum^2)]
  exact (mul_le_mul_of_nonneg_left (h j k jk) (norm_nonneg _)).trans
    (g.on_zero w (g.base.sys.sub (live k)) (g.base.sys.sub (live j))).2

theorem domain (P Q w : List A) :
    Bound (Frame.difference φ P Q) (W w 0) g.h (2*g.C) := by
  have sub : ball (W w 0) g.h ⊆ Ω :=
    ball_subset_closedBall.trans ((g.margin _ (g.stays w g.origin)).trans g.base.inside)
  refine ⟨g.pos,((F.hol Q).differentiableOn.sub (F.hol P).differentiableOn).mono sub,?_⟩
  intro x hx
  rw [Frame.difference,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (g.bound _ (F.maps Q (sub hx))) (g.bound _ (F.maps P (sub hx))))

end Newton

end CutOverlaps.History.Sets.Scan
