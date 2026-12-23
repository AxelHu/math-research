import CutOverlaps.HistoryScanNewton

/-! Each step in the Newton expansion pays for a factor t
in the function and in its Lipschitz constant. -/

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

variable {U : ℝ}

theorem contract (ps : 0 < σ) (pc : 0 < C) (pt : 0 < t) (pu : 0 < U)
    {a b : ℝ} (na : 0 ≤ a) (u : a ≤ C*t) (v : b ≤ U*(σ/t)) :
    a*b ≤ C*U*σ := by
  apply (mul_le_mul_of_nonneg_left v na).trans
  refine (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ U*(σ/t))).trans ?_
  field_simp
  exact le_rfl

theorem lift (geom : Geometry B I C t) (ps : 0 < σ) (pu : 0 < U)
    (pl : 0 < L) (hx : x ∈ I) (hx' : ‖f (B x)‖ ≤ L*σ)
    (small : control (dslope f (B x)) B I (U*(σ/t))) :
    control f B I ((L+2*C*U)*σ) := by
  have pc := geom.up
  have pt := geom.pos
  constructor
  · intro y hy
    have small' : ‖f (B y)-f (B x)‖ ≤ C*U*σ := by
      rw [same,norm_mul,←dist_eq_norm]
      exact contract ps pc pt pu dist_nonneg (geom.size _ hy _ hx) (small.1 _ hy)
    refine (norm_le_norm_sub_add (f (B y)) (f (B x))).trans ?_
    linarith only [small',hx',show 0 ≤ C*U*σ by positivity]
  intro y hy z hz
  let g := dslope f (B x)
  have key : f (B y)-f (B z) =
      (B y-B x)*(g (B y)-g (B z)) + (B y-B z)*g (B z) := by
    rw [show f (B y)-f (B z) = (f (B y)-f (B x)) - (f (B z)-f (B x)) by abel,
      same f (B y),same f (B z)]
    unfold g
    ring
  have u : ‖(B y-B x)*(g (B y)-g (B z))‖ ≤ C*U*σ*dist y z := by
    rw [norm_mul,←dist_eq_norm]
    refine (mul_le_mul (geom.size y hy x hx) (small.2 _ hy _ hz) (norm_nonneg _) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (contract ps pc pt pu (by positivity) le_rfl le_rfl) dist_nonneg
  have v : ‖(B y-B z)*g (B z)‖ ≤ C*U*σ*dist y z := by
    rw [norm_mul,←dist_eq_norm]
    refine (mul_le_mul (geom.lip y hy z hz) (small.1 _ hz) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (contract ps pc pt pu (by positivity) le_rfl le_rfl) dist_nonneg
  rw [key]
  refine (norm_add_le _ _).trans ((add_le_add u v).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ L*σ by positivity]) dist_nonneg

end Newton

end CutOverlaps.History.Sets.Scan
