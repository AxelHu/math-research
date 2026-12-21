import CutOverlaps.UnivalentTubes

/-! A common complex domain for a finite real analytic
family. Forward invariance on the original interval may
include contacts at the endpoints. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Lift
open Components

variable {A : Type*} {f : A → ℝ → ℝ} {g : A → ℂ → ℂ} {I : Set ℝ}

def line (I : Set ℝ) := Complex.ofReal '' I

theorem line_compact (compact : IsCompact I) : IsCompact (line I) :=
  compact.image Complex.continuous_ofReal

theorem line_convex (interval : Convex ℝ I) : Convex ℝ (line I) :=
  interval.linear_image Complex.ofRealCLM.toLinearMap

theorem line_live (live : I.Nonempty) : (line I).Nonempty :=
  live.image _

theorem line_real (x : ℂ) (hx : x ∈ line I) : x.im = 0 := by
  obtain ⟨y,_,rfl⟩ := hx
  exact Complex.ofReal_im _

structure Trace (f : A → ℝ → ℝ) (g : A → ℂ → ℂ) (I : Set ℝ) : Prop where
  hol : ∀ a, AnalyticOnNhd ℂ (g a) (line I)
  eq : ∀ a, ∀ x ∈ I, g a x = (f a x:ℂ)
  slope : ∀ a, ∀ x ∈ I, deriv (g a) (x:ℂ) = Complex.ofReal (deriv (f a) x)

theorem trace (smooth : ∀ a, AnalyticOnNhd ℝ (f a) I) : ∃ g, Trace f g I := by
  choose g e using fun a => lift (smooth a)
  refine ⟨g,?_,fun a x hx => (e a x hx).2.1,fun a x hx => (e a x hx).2.2⟩
  rintro a _ ⟨x,hx,rfl⟩
  exact (e a x hx).1

namespace Trace

variable (h : Trace f g I)

include h

theorem forward (inv : ∀ a, MapsTo (f a) I I) (a : A) : MapsTo (g a) (line I) (line I) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f a x,inv a hx,(h.eq a x hx).symm⟩

theorem moves (diff : ¬ ∃ x ∈ I, ∀ a, f a x = x) :
    ¬ ∃ x ∈ line I, ∀ a, g a x = x := by
  rintro ⟨_,⟨x,hx,rfl⟩,eq⟩
  exact diff ⟨x,hx,fun a => Complex.ofReal_injective ((h.eq a x hx).symm.trans (eq a))⟩

theorem derivative (bound : ∀ a, ∀ x ∈ I, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1) :
    ∀ a, ∀ x ∈ line I, deriv (g a) x ≠ 0 ∧ ‖deriv (g a) x‖ < 1 := by
  rintro a _ ⟨x,hx,rfl⟩
  rw [←norm_pos_iff,h.slope a x hx,Complex.norm_real,Real.norm_eq_abs]
  exact bound a x hx

theorem pairs (interval : Convex ℝ I) (smooth : ∀ a, AnalyticOnNhd ℝ (f a) I)
    (bound : ∀ a, ∀ x ∈ I, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1) :
    ∀ a, ∀ x ∈ line I, ∀ y ∈ line I, x ≠ y →
      g a x ≠ g a y ∧ dist (g a x) (g a y) < dist x y := by
  rintro a _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
  rw [h.eq a x hx,h.eq a y hy,Complex.isometry_ofReal.dist_eq,Complex.isometry_ofReal.dist_eq]
  have ordered {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (lt : u < v) :=
    real_pair interval (smooth a) (fun t ht => abs_pos.mp (bound a t ht).1)
      (fun t ht => (bound a t ht).2) hu hv lt
  rcases (show x ≠ y from fun e => ne (congrArg Complex.ofReal e)).lt_or_gt with lt|gt
  · obtain ⟨diff,short⟩ := ordered hx hy lt
    exact ⟨fun e => diff (Complex.ofReal_injective e),short⟩
  obtain ⟨diff,short⟩ := ordered hy hx gt
  rw [dist_comm,dist_comm x]
  exact ⟨fun e => diff (Complex.ofReal_injective e.symm),short⟩

end Trace
end CutOverlaps.Lift
