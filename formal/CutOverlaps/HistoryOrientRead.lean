import CutOverlaps.HistoryOrientSignal

/-! Exact derivative identity at the center of a group. The selected
logarithm is uniformly bounded in its imaginary coordinate only. -/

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

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} (P : X → List A) (R : Y → List A) (B : Z → List A)
    (L : Bool → List A) (T : ℕ → Bool → List A)

variable {L} (p : LogPair φ V L)

theorem represents_lift (D : ℝ) (s : Bool) (v : ℂ) :
    Represents D (lift D s v) (Complex.exp v) := by
  refine ⟨by rw [Complex.norm_exp,Complex.norm_exp,lift_re],fun ne => ?_⟩
  simp only [lift,ne,if_false]

include d in
theorem represents (s : Env X Y J) (b : Bool) (v : Z) :
    Represents D (signal P R B T D p s b v)
      (deriv (W (front P B L T s b v)) (W (R s.1.1.2) 0)) := by
  let y := W (R s.1.1.2) 0
  have hy : y ∈ K := maps d _ d.base.zero
  have deflt := Represents.of_eq (D := D)
    (Complex.exp_log (nonzero d (front P B L T s true v) hy))
  cases b
  · let H := T s.1.2.val s.2 ++ B v
    have hz := maps d H hy
    let z := W H y
    have eq : z = W (T s.1.2.val s.2) (sample φ R B s.1.1.2 v) := by
      unfold z H
      rw [word_append]
      rfl
    have rep := deflt.add (represents_lift D s.2 (p.G (P s.1.1.1) z))
    rw [p.exp _ _ (on_set d hz)] at rep
    have e : deriv (W (front P B L T s true v)) y *
        (deriv (W (P s.1.1.1 ++ L false)) z /
          deriv (W (P s.1.1.1 ++ L true)) z) =
        deriv (W (front P B L T s false v)) y := by
      unfold front
      rw [chain d _ H hy,chain d _ H hy]
      change deriv _ z * deriv _ y * (_ / _) = deriv _ z * deriv _ y
      have nz : deriv (W (P s.1.1.1 ++ L true)) z ≠ 0 := nonzero d _ hz
      rw [mul_right_comm,mul_div_cancel₀ _ nz]
    rw [e,eq] at rep
    exact rep
  exact deflt

include d in
theorem signal_bound (s : Env X Y J) (b : Bool) (v : Z) :
    |(signal P R B T D p s b v).im| ≤ Real.pi + 2*p.C := by
  let z := W (T s.1.2.val s.2) (sample φ R B s.1.1.2 v)
  have hz := maps d (T s.1.2.val s.2) (sample_mem d R B s.1.1.2 v)
  have bd := p.bound (P s.1.1.1) z (on_set d hz)
  cases b
  · simp only [signal,Bool.false_eq_true,if_false,Complex.add_im,Complex.log_im]
    refine (abs_add_le _ _).trans (add_le_add (Complex.abs_arg_le_pi _) ?_)
    exact (Complex.abs_im_le_norm _).trans ((lift_bound _ _ _).trans
      (mul_le_mul_of_nonneg_left bd (by norm_num)))
  simp only [signal,if_true,Complex.log_im]
  exact (Complex.abs_arg_le_pi _).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) ((norm_nonneg _).trans bd)))

end CutOverlaps.History.Oriented
