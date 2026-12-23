import CutOverlaps.HistoryVarTransport
import CutOverlaps.HistoryVarNarrow

/-! Compress a word to a single homothety and realize a quotient
by projecting translations. These two operations commute. -/

noncomputable section
open Set Filter Topology MeasureTheory
open MobiusOverlaps.Cuts (Word Path block)
open scoped Classical InnerProductSpace
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module Guard

variable {A B : Type*} {q : Frame A} {w u : List A} {x : Index}
    {K : Set ℂ} {V : Submodule ℝ ℂ} {n m : ℕ} {r : Schedule A}

theorem signed (q : Frame A) (real : q.real) (w : List A) :
    ((lin q w).re : ℂ) = lin q w := by
  induction w with
  | nil => simp [lin_nil]
  | cons i w ih =>
    rw [lin_cons,Complex.mul_re,real,zero_mul,sub_zero,Complex.ofReal_mul,ih]
    exact congrArg (· * lin q w) (q.signed real i)

theorem shrinks (q : Frame A) (w : List A) (live : w ≠ []) : ‖lin q w‖ < 1 := by
  cases w with
  | nil => contradiction
  | cons i w =>
    rw [lin_cons,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le q w)).trans_lt (q.size i).2

theorem fits (q : Frame A) (w : List A) : ‖shift q w‖ + ‖lin q w‖ ≤ 1 := by
  induction w with
  | nil => simp [lin_nil,shift_nil]
  | cons i w ih =>
    rw [lin_cons,shift_cons,norm_mul]
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_mul]
    linarith only [q.bound i,mul_le_mul_of_nonneg_left ih (norm_nonneg (q.a i))]

def frame (q : Frame A) (W : B → List A) (live : ∀ i, W i ≠ []) : Frame B where
  a i := lin q (W i)
  b i := shift q (W i)
  size i := ⟨Guard.norm_pos _ _,shrinks _ _ (live i)⟩
  bound i := fits q (W i)

variable {W : B → List A} (live : ∀ i, W i ≠ [])

theorem frame_real (real : q.real) : (frame q W live).real := by
  intro i
  exact (congrArg Complex.im (signed q real (W i))).symm.trans (Complex.ofReal_im _)

theorem frame_map (q : Frame A) (i : B) :
    (frame q W live).map i = RealMultipliers.word q.map (W i) :=
  funext fun z => (Guard.affine q _ z).symm

theorem Region.frame (c : Region q K) : Region (Variation.frame q W live) K where
  compact := c.compact
  live := c.live
  maps i := by
    rw [frame_map]
    induction W i with
    | nil => exact mapsTo_id _
    | cons a w ih => exact (c.maps a).comp ih

def project (q : Frame A) (V : Submodule ℝ ℂ) : Frame A where
  a := q.a
  b i := Vᗮ.starProjection (q.b i)
  size := q.size
  bound i := (add_le_add (Vᗮ.norm_starProjection_apply_le _) le_rfl).trans (q.bound i)

theorem projected_lin (q : Frame A) (V : Submodule ℝ ℂ) (w : List A) :
    lin (project q V) w = lin q w := rfl

theorem project_mul (V : Submodule ℝ ℂ) {a : ℂ} (h : (a.re:ℂ) = a) (z : ℂ) :
    Vᗮ.starProjection (a * z) = a * Vᗮ.starProjection z := by
  have e := map_smul Vᗮ.starProjection a.re z
  change Vᗮ.starProjection (a.re • z) = a.re • Vᗮ.starProjection z at e
  simpa only [Complex.real_smul,h] using e

theorem project_shift (real : q.real) (V : Submodule ℝ ℂ) (w : List A) :
    shift (project q V) w = Vᗮ.starProjection (shift q w) := by
  induction w with
  | nil => simp [shift_nil]
  | cons i w ih =>
    rw [shift_cons,shift_cons,ih,map_add,project_mul V (q.signed real i)]
    rfl

end CutOverlaps.History.Sets.Variation
