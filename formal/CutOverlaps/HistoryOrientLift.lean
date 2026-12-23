import CutOverlaps.HistoryOrientDilation

/-! A uniform frame for arbitrary point samples. On the real axis
the auxiliary coordinate is either zero or a copy of the first.
Its entropy will be subtracted before reading the actual derivatives. -/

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

def lift (D : ℝ) (s : Bool) (z : ℂ) : ℂ :=
  if D = 1 then ⟨z.re,if s then z.re else 0⟩ else z

theorem lift_re (D : ℝ) (s : Bool) (z : ℂ) : (lift D s z).re = z.re := by
  unfold lift
  split <;> rfl

theorem lift_distance (D : ℝ) (s : Bool) (z w : ℂ) :
    dist (lift D s z) (lift D s w) ≤ 2 * dist z w := by
  have h : |z.re - w.re| ≤ ‖z-w‖ := Complex.abs_re_le_norm (z-w)
  rw [dist_eq_norm,dist_eq_norm,two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [Complex.sub_re,lift_re,lift_re]
    exact h
  rw [Complex.sub_im]
  by_cases one : D = 1
  · cases s
    · simp [lift,one]
    · simpa [lift,one] using h
  simpa [lift,one] using Complex.abs_im_le_norm (z-w)

theorem lift_bound (D : ℝ) (s : Bool) (z : ℂ) :
    ‖lift D s z‖ ≤ 2 * ‖z‖ := by
  have e : lift D s 0 = 0 := by unfold lift;split <;> cases s <;> rfl
  simpa only [e,dist_zero_right] using lift_distance D s z 0

theorem lift_area (one : D = 1) (z w : ℂ) :
    |Step.detPlane (lift D false z - lift D false w)
      (lift D true z - lift D true w)| = |z.re - w.re|^2 := by
  simp [lift,one,Step.detPlane,abs_mul,sq]

def direction (p : LogPair φ V L) (T : ℕ → Bool → List A)
    (D : ℝ) (U : List A) (j : ℕ) (b : Bool) (z : ℂ) :=
  lift D b (p.G U (W (T j b) z))

structure Uniform (p : LogPair φ V L) (K : Set ℂ) (D : ℝ)
    (T : ℕ → Bool → List A) (a h : ℝ) : Prop where
  pos : 0 < a
  big : 0 < h
  frame : ∀ {Y : Type} (f : Y → ℂ), (∀ y, f y ∈ K) → ∀ (U : List A) (j : ℕ),
    Frame (fun y => (period j:ℂ) * f y)
      (fun b y => direction p T D U j b (f y)) a h

theorem LogPair.upper (p : LogPair φ V L) (g : Disks.Ground F K D I V i r)
    (U : List A) (j m : ℕ) (b : Bool) (small : ‖r^m‖ ≤ period j)
    (hz : z ∈ K) (hw : w ∈ K) :
    dist (lift D b (p.G U (r^m*z))) (lift D b (p.G U (r^m*w))) ≤
      (2*p.hi) * dist ((period j:ℂ)*z) ((period j:ℂ)*w) := by
  have sub : K ⊆ V := g.base.sub.trans (interior_subset.trans g.base.sys.sub)
  refine (lift_distance _ _ _ _).trans ?_
  have h := (p.metric U _ (sub (dilation g m hz)) _ (sub (dilation g m hw))).2
  rw [stretch] at h
  rw [shrink,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right small dist_nonneg) p.big.le)) (by norm_num)

end CutOverlaps.History.Oriented
