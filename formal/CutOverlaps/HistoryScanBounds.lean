import CutOverlaps.HistoryScanRatio

/-! Uniform control of the coefficient and the step. The
integer budget is fixed before the scale and the packet. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

structure Budget (g : Ground F K D I V i r) (S : ℝ) (M : ℕ) : Prop where
  one : 1 ≤ M
  change : g.data.loss ≤ M
  value : angle r*S ≤ M
  rate : angle r * g.data.loss * S ≤ M

theorem budget (S : ℝ) : ∃ M, Budget g S M := by
  obtain ⟨M,h⟩ := exists_nat_gt (max (max 1 g.data.loss)
    (max (angle r*S) (angle r*g.data.loss*S)))
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := (and_congr max_lt_iff max_lt_iff).mp (max_lt_iff.mp h)
  exact ⟨M,by exact_mod_cast (show 1 ≤ (M:ℝ) from a.le), b.le,c.le,d.le⟩

def tilt (φ : A → ℂ → ℂ) (B₀ : List A) (τ h x : ℂ) :=
  h * column φ B₀ τ x

theorem column_data (large : Budget g S M) (pt : 0 < t) (st : t ≤ 1) (pe : 0 ≤ ε)
    (se : ε ≤ 1) (hτ : τ ≠ 0) (a : ℂ) (ha : ‖a‖ = t)
    (short : g.data.maximum*‖τ‖ ≤ ε*t*‖deriv (W B₀) 0‖)
    (long : g.data.maximum*t*‖deriv (W B₀) 0‖ ≤ S*‖τ‖)
    (f : ℂ → ℝ) (cf : controlled r f) (h : ℂ) (hh : ‖h‖ ≤ 1) :
    Walk.Column I M t ε (tilt φ B₀ τ h) (f ∘ dual φ B₀ τ a) 0 := by
  have loss := g.data.loss_nn
  have upper (z) (hz : z ∈ I) : ‖column φ B₀ τ z‖ ≤ ε*t := column_bound g hz short
  have route (z) (hz : z ∈ I) : ‖dual φ B₀ τ a z‖ ≤ S :=
    dual_bound g hz hτ (by rwa [ha])
  refine ⟨st,pe,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [tilt,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (upper x hx)
  · intro x hx y hy
    rw [tilt,tilt,dist_eq_norm,←mul_sub,norm_mul,←dist_eq_norm]
    refine (mul_le_of_le_one_left dist_nonneg hh).trans
      ((relative g hx hy τ B₀).trans ?_)
    have u := (upper x hx).trans (mul_le_of_le_one_left pt.le se)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul large.change u (norm_nonneg _) (Nat.cast_nonneg _)) dist_nonneg
  · intro x hx
    exact (cf.1 _).trans
      ((mul_le_mul_of_nonneg_left (route _ hx) (angle_pos _).le).trans large.value)
  · intro x hx y hy
    refine (cf.2 _ _).trans ((mul_le_mul_of_nonneg_left
      (relative_dual g hx hy τ a B₀) (angle_pos _).le).trans ?_)
    have hv := mul_le_mul_of_nonneg_left (route _ hy) (mul_nonneg (angle_pos r).le loss)
    linarith only [mul_le_mul_of_nonneg_right (hv.trans large.rate)
      (dist_nonneg (x:=x) (y:=y))]
  intro x _ y _
  simp only [Pi.zero_apply,dist_self]
  positivity

end Frame

end CutOverlaps.History.Sets.Scan
