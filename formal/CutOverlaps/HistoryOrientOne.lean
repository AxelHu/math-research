import CutOverlaps.HistoryOrientLift

/-! The auxiliary coordinate turns one-dimensional separation into
a transverse pair, with the same stopping exponent in both directions. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

namespace LogPair
open Disks
variable (p : LogPair φ V L) (g : Ground F K D I V i r)

include g in
theorem on_axis (one : D = 1) :
    ∃ T : ℕ → Bool → List A, ∃ a h : ℝ, Uniform p K D T a h := by
  have ph := p.big
  let ρ := Real.pi / (2 * p.hi)
  have pr : 0 < ρ := div_pos Real.pi_pos (by positivity)
  obtain ⟨a,pa,k,good⟩ := shifts g pr
  let T := fun (j : ℕ) (_ : Bool) => List.replicate (k j) i
  refine ⟨T,(p.lo*a)^2,2*p.hi,pow_pos (mul_pos p.pos pa) _,by positivity,?_⟩
  intro Y f hf U j
  obtain ⟨lower,upper,tiny⟩ := good j
  have sub : K ⊆ V := g.base.sub.trans (interior_subset.trans g.base.sys.sub)
  have act (b : Bool) (y : Y) :
      direction p T D U j b (f y) = lift D b (p.G U (r^(k j) * f y)) := by
    unfold direction T
    rw [g.anchor _ (g.base.core.sub (hf y))]
  constructor
  · intro x y
    simp only [act,lift_area one]
    have hy := dilation g (k j) (hf y)
    have hx := dilation g (k j) (hf x)
    obtain ⟨low,up⟩ := p.metric U _ (sub hy) _ (sub hx)
    have close := dist_triangle_right (r^(k j) * f y) (r^(k j) * f x) 0
    have inside := lt_of_le_of_lt close (add_lt_add (mem_ball.mp (tiny _ le_rfl _ (hf y)))
      (mem_ball.mp (tiny _ le_rfl _ (hf x))))
    have small := up.trans_lt (mul_lt_mul_of_pos_left inside ph)
    have e : p.hi * (ρ + ρ) = Real.pi := by unfold ρ;field_simp;ring
    rw [e] at small
    rw [p.axis_dist g one U hy hx small,shrink,← mul_pow]
    rw [stretch] at low
    apply pow_le_pow_left₀ (mul_nonneg (mul_pos p.pos pa).le
      (mul_nonneg (period_pos _).le dist_nonneg))
    rw [mul_assoc,← mul_assoc a]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lower dist_nonneg)
      p.pos.le).trans low
  intro b x y
  rw [act,act]
  exact p.upper g U j (k j) b upper (hf y) (hf x)

end LogPair

end CutOverlaps.History.Oriented
