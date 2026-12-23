import CutOverlaps.HistoryOrientChain

/-! Only the imaginary parts need a uniform bound. The real
translation depends on the visible words and can be arbitrarily large. -/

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

def angular (p : LogPair φ V L) (m : ℕ) :=
  m * (Real.pi + 2*p.C + Real.pi)

include d in
theorem angular_nn (m : ℕ) : 0 ≤ angular p m := by
  have t := (norm_nonneg _).trans (p.bound [] _ d.center)
  unfold angular
  positivity

include d in
theorem angular_bound (u : Record X Y Z J m) (z : ℂ) :
    |(PlaneGain.selected (signal P R B T D p) m u + offset φ P R z u.1).im| ≤
      angular p m := by
  induction m with
  | zero => simp [PlaneGain.selected,offset,angular]
  | succ m ih =>
    have pay := signal_bound d P R B T p (u.1 0).1 (u.1 0).2 (u.2 0)
    rw [head_term,offset,add_add_add_comm,Complex.add_im]
    have e : angular p (m+1) = Real.pi + 2*p.C + Real.pi + angular p m := by
      unfold angular
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (rest u)))
    rw [Complex.add_im,Complex.log_im]
    exact (abs_add_le _ _).trans (add_le_add pay (Complex.abs_arg_le_pi _))

end CutOverlaps.History.Oriented
