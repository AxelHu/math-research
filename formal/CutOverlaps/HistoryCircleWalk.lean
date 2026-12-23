import CutOverlaps.HistoryCircleFollow
import CutOverlaps.HistoryRoutePath

/-! A row of independent transition witnesses forms a single
polynomial array. Equal endpoints bound the difference on the
entire starting image. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Circle
open Direct

variable {I : Set ℂ} {s d D k n : ℕ} {C : Fin s → MarkerChart I}
    {r M h ε L : ℝ}

open Recovery (growth growth_mono growth_big)
open Route

def Link (c : MarkerChart I) (d D : ℕ) (r h ε : ℝ) (f g : ℂ → ℂ) : Prop :=
  ∃ z : Fin (D+1) → ℂ, ‖z‖ ≤ r ∧ (∀ j, d < j.val → ‖z j‖ ≤ h) ∧
    ∀ t ∈ I, ‖applyStep c z (f t) - g t‖ ≤ ε

theorem idle {c : MarkerChart I} {f : ℂ → ℂ}
    (loc : MapsTo f I I) (hr : 0 ≤ r) (hh : 0 ≤ h) (he : 0 ≤ ε) :
    Link c d D r h ε f f := by
  refine ⟨0,by simpa using hr,fun _ _ => by simpa using hh,?_⟩
  intro t ht
  simpa only [applyStep,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,
    c.left (loc ht),sub_self,norm_zero] using he

variable {X J : Type*} {A : X → ℂ → ℂ} {e : ℕ → X → X → Prop}
    {u v : ℕ → X}

theorem pack (hr : 0 ≤ r)
    (edge : ∀ i : Fin s, ∀ x y, e i x y → Link (C i) d D r h ε (A x) (A y))
    (path : Walk e s u) :
    ∃ p : Coeff s D, ‖p‖ ≤ r ∧ High d p h ∧
      ∀ t ∈ I, Follows C p (fun j => A (u j) t) ε := by
  choose z small high good using fun i : Fin s => edge i _ _ (path i i.isLt)
  let p : Coeff s D := fun w => z w.1 w.2
  refine ⟨p,?_,fun w hw => high _ _ hw,fun t ht i => ?_⟩
  · exact (pi_norm_le_iff_of_nonneg hr).mpr fun w =>
      (norm_le_pi_norm (z w.1) w.2).trans (small _)
  rw [move_eq]
  exact good i t ht

theorem observe_walk (step : ∀ i, Regular I (move C D i) 0 r M)
    (big : 1 ≤ M) (nn : 0 ≤ ε) (room : growth M s * ε ≤ r)
    (loc : ∀ x, MapsTo (A x) I I)
    {p q : Coeff s D} (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r)
    (run : ∀ t ∈ I, Follows C p (fun j => A (u j) t) ε)
    (run' : ∀ t ∈ I, Follows C q (fun j => A (v j) t) ε)
    (start : u 0 = v 0) (finish : u s = v s) :
    ∀ x ∈ A (u 0) '' I, ‖flow C D s (x,q) - flow C D s (x,p)‖ ≤ 2*(growth M s * ε) := by
  rintro _ ⟨t,ht,rfl⟩
  have a := (shadow step big nn room hp (fun _ _ => loc _ ht) (run t ht) le_rfl)
  have b := (shadow step big nn room hq (fun _ _ => loc _ ht) (run' t ht) le_rfl)
  rw [←start,←finish] at b
  rw [norm_sub_rev] at a
  rw [two_mul]
  exact (triangle _ (A (u s) t) _).trans (add_le_add b a)


end CutOverlaps.History.Circle
