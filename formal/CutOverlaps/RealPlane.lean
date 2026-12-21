import CutOverlaps.LimitReadings
import Mathlib.Analysis.Complex.Basic

/-! The usual one- and two-coordinate observations come from
the original maps. In the invariant-line case the enlargement
may remain complex. Only the closed invariant core needs to
lie on the real axis in the chosen coordinates. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Shrinking

variable {A X : Type*} [MetricSpace X] [CompactSpace X] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A → Action X} (h : Shrinking f) (x₀ : X)

def line {e : X → ℝ} (iso : Isometry e) : Phase.Presentation f Unit :=
  h.coordinates x₀ isClosed_univ ⟨x₀,mem_univ _⟩ (fun _ _ _ => mem_univ _)
    (fun _ : Unit => e) (fun _ => iso.continuous)
    (fun x y _ => by rw [←Real.dist_eq,iso.dist_eq])
    (by
      intro x _ y _ r nn near
      have a := near ()
      rw [←Real.dist_eq,iso.dist_eq] at a
      linarith only [a,nn])

def plane {e : X → ℂ} (iso : Isometry e) : Phase.Presentation f Bool :=
  h.coordinates x₀ isClosed_univ ⟨x₀,mem_univ _⟩ (fun _ _ _ => mem_univ _)
    (fun i : Bool => cond i (Complex.im ∘ e) (Complex.re ∘ e))
    (by
      intro i
      cases i
      · exact Complex.continuous_re.comp iso.continuous
      exact Complex.continuous_im.comp iso.continuous)
    (by
      intro x y i
      rw [←iso.dist_eq x y,dist_eq_norm]
      cases i
      · exact Complex.abs_re_le_norm (e x - e y)
      exact Complex.abs_im_le_norm (e x - e y))
    (by
      intro x _ y _ r _ near
      rw [←iso.dist_eq x y,dist_eq_norm,two_mul]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (near false) (near true)))

def axis {e : X → ℂ} (iso : Isometry e) {K : Set X} (closed : IsClosed K)
    (live : K.Nonempty) (inv : ∀ a, MapsTo (f a).map K K)
    (real : ∀ x ∈ K, (e x).im = 0) : Phase.Presentation f Unit :=
  h.coordinates x₀ closed live inv (fun _ : Unit => Complex.re ∘ e)
    (fun _ => Complex.continuous_re.comp iso.continuous)
    (by
      intro x y _
      rw [←iso.dist_eq x y,dist_eq_norm]
      exact Complex.abs_re_le_norm (e x - e y))
    (by
      intro x hx y hy r nn near
      rw [←iso.dist_eq x y,dist_eq_norm,two_mul]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (near ()) ?_)
      simpa only [Complex.sub_im,real x hx,real y hy,sub_zero,abs_zero] using nn)

end CutOverlaps.Components.Shrinking
