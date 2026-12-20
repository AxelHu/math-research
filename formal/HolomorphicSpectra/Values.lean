import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Three optimization problems on a compact set of rate pairs

The first coordinate is the exact entropy rate divided by the mean
contraction loss. The second is the relative entropy rate divided by
the same loss. Only compactness and nonemptiness are used here.
-/

noncomputable section
namespace HolomorphicSpectra
open Set

abbrev Point := ℝ × ℝ

def line (u : ℝ) (x : Point) : ℝ := x.1 - u * x.2

def capped (d c : ℝ) (x : Point) : ℝ := min d x.1 - c * x.2

def pressure (A : Set Point) (u : ℝ) : ℝ := sSup (line u '' A)

def spatial (A : Set Point) (d c : ℝ) : ℝ := sSup (capped d c '' A)

def stationary (A : Set Point) (d c : ℝ) : ℝ :=
  spatial (convexHull ℝ A) d c

def Strict (A : Set Point) (d c : ℝ) : Prop :=
  spatial A d c < stationary A d c

variable {A : Set Point} {c d u s : ℝ} {x : Point}

theorem line_continuous (u : ℝ) : Continuous (line u) :=
  continuous_fst.sub (continuous_const.mul continuous_snd)

theorem capped_continuous (d c : ℝ) : Continuous (capped d c) :=
  (continuous_const.min continuous_fst).sub (continuous_const.mul continuous_snd)

theorem pressure_continuous (h : IsCompact A) : Continuous (pressure A) := by
  apply h.continuous_sSup (f := line)
  exact continuous_snd.fst.sub (continuous_fst.mul continuous_snd.snd)

theorem pressure_attained (h : IsCompact A) (ne : A.Nonempty) (u : ℝ) :
    ∃ x ∈ A, pressure A u = line u x ∧ ∀ y ∈ A, line u y ≤ line u x :=
  h.exists_sSup_image_eq_and_ge ne (line_continuous u).continuousOn

theorem spatial_attained (h : IsCompact A) (ne : A.Nonempty) (d c : ℝ) :
    ∃ x ∈ A, spatial A d c = capped d c x ∧ ∀ y ∈ A, capped d c y ≤ capped d c x :=
  h.exists_sSup_image_eq_and_ge ne (capped_continuous d c).continuousOn

theorem le_pressure (h : IsCompact A) (hx : x ∈ A) (u : ℝ) :
    line u x ≤ pressure A u :=
  le_csSup (h.image (line_continuous u)).bddAbove (mem_image_of_mem _ hx)

theorem le_spatial (h : IsCompact A) (hx : x ∈ A) (d c : ℝ) :
    capped d c x ≤ spatial A d c :=
  le_csSup (h.image (capped_continuous d c)).bddAbove (mem_image_of_mem _ hx)

theorem pressure_le (ne : A.Nonempty) (b : ∀ y ∈ A, line u y ≤ s) :
    pressure A u ≤ s := by
  apply csSup_le (ne.image _)
  rintro _ ⟨y, hy, rfl⟩
  exact b y hy

theorem hull_line_bound (b : ∀ y ∈ A, line u y ≤ s) :
    ∀ y ∈ convexHull ℝ A, line u y ≤ s := by
  have cv : Convex ℝ {z : Point | line u z ≤ s} := by
    intro x hx y hy a b ha hb hab
    change line u x ≤ s at hx
    change line u y ≤ s at hy
    change line u (a • x + b • y) ≤ s
    calc
      _ = a * line u x + b * line u y := by
        simp only [line, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      _ ≤ a * s + b * s :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = s := by rw [← add_mul, hab, one_mul]
  exact fun _ hy => convexHull_min (fun z hz => b z hz) cv hy

theorem hull_cost_bound (b : ∀ y ∈ A, s ≤ y.2) :
    ∀ y ∈ convexHull ℝ A, s ≤ y.2 := by
  have cv : Convex ℝ {z : Point | s ≤ z.2} := by
    intro x hx y hy a b ha hb hab
    change s ≤ x.2 at hx
    change s ≤ y.2 at hy
    change s ≤ a * x.2 + b * y.2
    calc
      s = a * s + b * s := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact fun _ hy => convexHull_min (fun z hz => b z hz) cv hy

theorem stationary_le (ne : A.Nonempty) (b : ∀ y ∈ convexHull ℝ A, capped d c y ≤ s) :
    stationary A d c ≤ s := by
  apply csSup_le ((ne.mono (subset_convexHull ℝ A)).image _)
  rintro _ ⟨y, hy, rfl⟩
  exact b y hy

theorem capped_le_line (d c : ℝ) (x : Point) : capped d c x ≤ line c x := by
  unfold capped line
  linarith [min_le_right d x.1]

theorem stationary_le_pressure (h : IsCompact A) (ne : A.Nonempty) (d c : ℝ) :
    stationary A d c ≤ pressure A c := by
  apply stationary_le ne
  intro y hy
  exact (capped_le_line d c y).trans (hull_line_bound (fun _ hx => le_pressure h hx c) y hy)

theorem le_stationary (h : IsCompact A) (hx : x ∈ convexHull ℝ A) (d c : ℝ) :
    capped d c x ≤ stationary A d c := by
  have hb : BddAbove (capped d c '' convexHull ℝ A) := by
    use pressure A c
    rintro _ ⟨y, hy, rfl⟩
    exact (capped_le_line d c y).trans (hull_line_bound (fun _ hz => le_pressure h hz c) y hy)
  exact le_csSup hb (mem_image_of_mem _ hx)

theorem spatial_le_stationary (h : IsCompact A) (ne : A.Nonempty) (d c : ℝ) :
    spatial A d c ≤ stationary A d c := by
  obtain ⟨x, hx, ex, _⟩ := spatial_attained h ne d c
  exact ex.trans_le (le_stationary h (subset_convexHull ℝ A hx) d c)

end HolomorphicSpectra
