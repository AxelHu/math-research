import CutOverlaps.HistoryScanFocus

/-! Interpolation on a small suffix. Successive divided
differences at the actual nodes eliminate all dependence
on an explicit Vandermonde inverse or a Taylor remainder. -/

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

def control (f B : ℂ → ℂ) (I : Set ℂ) (σ : ℝ) :=
  (∀ x ∈ I, ‖f (B x)‖ ≤ σ) ∧
  ∀ x ∈ I, ∀ y ∈ I, ‖f (B x) - f (B y)‖ ≤ σ*dist x y

structure Geometry (B : ℂ → ℂ) (I : Set ℂ) (C t : ℝ) : Prop where
  up : 0 < C
  pos : 0 < t
  size : ∀ x ∈ I, ∀ y ∈ I, dist (B x) (B y) ≤ C*t
  lip : ∀ x ∈ I, ∀ y ∈ I, dist (B x) (B y) ≤ C*t*dist x y

def tight (B : ℂ → ℂ) (I : Set ℂ) (a : ℂ) (R : ℝ) (d : ℕ) :=
  ∀ x ∈ I, dist (B x) a < R / 4^d / 4

theorem shift (h : Bound f a R M) (near : dist u a < R/4) :
    Bound f u (R/2) M := by
  have : ball u (R/2) ⊆ ball a R := ball_subset_ball' (by linarith only [h.positive,near])
  exact ⟨half_pos h.positive,h.smooth.mono this,fun _ hv => h.bound _ (this hv)⟩

theorem next (h : Bound f a R M) (near : dist u a < R/4) :
    Bound (dslope f u) a (R/4) (2*M/(R/2)) := by
  have x := (shift h near).derivative
  have sub : ball a (R/4) ⊆ ball u (R/2) :=
    ball_subset_ball' (by rw [dist_comm]; linarith only [near])
  exact ⟨by have := h.positive; positivity,x.smooth.mono sub,fun _ hv => x.bound _ (sub hv)⟩

theorem same (f : ℂ → ℂ) (x y : ℂ) :
    f x - f y = (x-y)*dslope f y x :=
  (sub_smul_dslope f y x).symm

theorem tight.near (ready : tight B I a R d) (hx : x ∈ I) (hr : 0 < R) :
    dist (B x) a < R/4 := by
  refine (ready _ hx).trans_le (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact div_le_self hr.le (one_le_pow₀ (by norm_num))

theorem tight.further (ready : tight B I a R (d+1)) :
    tight B I a (R/4) d := by
  intro x hx
  simpa only [pow_succ',← div_div] using ready _ hx

theorem base (h : Bound f a R M) (geom : Geometry B I C t) (ready : tight B I a R 0)
    (pt : t ≤ 1) (big : 1 ≤ σ) :
    control f B I ((M+2*M/(R/2)*C)*σ) := by
  have nn := h.nn
  have pr := h.positive
  have pc := geom.up
  have room := le_mul_of_one_le_right (by positivity : 0 ≤ M+2*M/(R/2)*C) big
  constructor
  · intro x hx
    exact (shift h (ready.near hx pr)).center.trans
      ((le_add_of_nonneg_right (by positivity)).trans room)
  intro x hx y hy
  have sx := ready.near hx pr
  have sy := ready.near hy pr
  have close : B x ∈ ball (B y) (R/2) := mem_ball.mpr (by
    linarith only [dist_triangle_right (B x) (B y) a,sx,sy])
  have le := ((shift h sy).derivative.bound _ close)
  rw [same,norm_mul,←dist_eq_norm,mul_comm]
  refine (mul_le_mul le (geom.lip x hx y hy) dist_nonneg (by positivity)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) pt).trans
    ((le_add_of_nonneg_left nn).trans room)) dist_nonneg

end Newton

end CutOverlaps.History.Sets.Scan
