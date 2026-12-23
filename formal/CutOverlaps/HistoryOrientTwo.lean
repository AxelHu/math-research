import CutOverlaps.HistoryOrientOne

/-! A true rotation by the extra letter provides the transverse
direction in the complex case, uniformly for all outer words. -/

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
theorem two_edges (two : D = 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (U : List A),
      ∀ z ∈ ball (0:ℂ) ρ, ∀ w ∈ ball (0:ℂ) ρ,
      |r.im| / 2 * (p.lo * dist z w)^2 ≤
        |Step.detPlane (p.G U z - p.G U w) (p.G U (r*z) - p.G U (r*w))| := by
  obtain ⟨ε,pe,area⟩ := Plane.area_stable (g.base.nonreal two)
  obtain ⟨ρ,pr,linear⟩ := p.linear (g := g) pe
  refine ⟨ρ,pr,fun U z hz w hw => ?_⟩
  by_cases eq : z = w
  · simp [eq]
  let c := (z-w)*deriv (p.G U) 0
  have pc : p.lo * dist z w ≤ ‖c‖ := by
    rw [mul_comm,dist_eq_norm]
    unfold c
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (p.lower_slope (g := g) U) (norm_nonneg _)
  have nz : c ≠ 0 := norm_pos_iff.mp ((mul_pos p.pos (dist_pos.mpr eq)).trans_le pc)
  have tiny (x : ℂ) (hx : x ∈ ball (0:ℂ) ρ) : r*x ∈ ball (0:ℂ) ρ := by
    rw [mem_ball,dist_zero_right,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) g.base.small.le)
      (by simpa only [mem_ball,dist_zero_right] using hx)
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg p.pos.le dist_nonneg) pc 2) (by positivity))
    (area _ _ c nz ?_ ?_)
  · exact (linear _ _ hz _ hw).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left pc pe.le)
  have h := linear U _ (tiny z hz) _ (tiny w hw)
  rw [show (r*z-r*w)*deriv (p.G U) 0 = r*c by unfold c;ring,stretch] at h
  have d := mul_le_of_le_one_left (dist_nonneg (x := z) (y := w)) g.base.small.le
  exact h.trans ((mul_le_mul_of_nonneg_left d (mul_pos pe p.pos).le).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left pc pe.le))

include g in
theorem in_plane (two : D = 2) :
    ∃ T : ℕ → Bool → List A, ∃ a h : ℝ, Uniform p K D T a h := by
  have one : D ≠ 1 := by rw [two];norm_num
  obtain ⟨ρ,pr,area⟩ := p.two_edges (g := g) two
  obtain ⟨a,pa,k,good⟩ := shifts g pr
  let n := fun (j : ℕ) (b : Bool) => if b then k j + 1 else k j
  let T := fun j b => List.replicate (n j b) i
  refine ⟨T,|r.im|/2*(p.lo*a)^2,2*p.hi,mul_pos (half_pos (abs_pos.mpr
    (g.base.nonreal two))) (pow_pos (mul_pos p.pos pa) _),mul_pos (by norm_num) p.big,?_⟩
  intro Y f hf U j
  obtain ⟨lower,upper,tiny⟩ := good j
  have act (b : Bool) (y : Y) :
      direction p T D U j b (f y) = lift D b (p.G U (r^(n j b) * f y)) := by
    unfold direction T
    rw [g.anchor _ (g.base.core.sub (hf y))]
  constructor
  · intro x y
    simp only [act,lift,one,if_false,n,Bool.false_eq_true,if_true,pow_succ' r (k j),mul_assoc r]
    refine le_trans ?_ (area U _ (tiny _ le_rfl _ (hf y)) _ (tiny _ le_rfl _ (hf x)))
    rw [shrink,stretch,mul_assoc (|r.im|/2),← mul_pow,mul_assoc p.lo,← mul_assoc a]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by have := p.pos;have := period_pos j;positivity)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right lower dist_nonneg) p.pos.le) 2) (by positivity)
  intro b x y
  rw [act,act]
  refine p.upper g U j (n j b) b ?_ (hf y) (hf x)
  refine le_trans ?_ upper
  rw [norm_pow,norm_pow]
  apply pow_le_pow_of_le_one g.base.pos.le g.base.small.le
  unfold n
  split <;> omega

include g in
theorem uniform : ∃ T : ℕ → Bool → List A, ∃ a h : ℝ, Uniform p K D T a h := by
  rcases g.base.shape with ⟨one,_⟩ | ⟨two,_⟩
  · exact p.on_axis (g := g) one
  exact p.in_plane (g := g) two

end LogPair

end CutOverlaps.History.Oriented
