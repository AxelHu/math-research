import CutOverlaps.HistoryJetIdentify
import CutOverlaps.HistoryJetFollow
import CutOverlaps.HistoryRoutePath

/-! Turn the independent polynomial error witnesses on the edges
of a walk into one coefficient array for the entire walk. -/

noncomputable section
open Set Filter Metric Topology DistinctPressure
open scoped Classical
namespace CutOverlaps.History.Recovery
open Jet
local notation "seg" => Icc (0:ℝ) 1

variable {s d D k n : ℕ} {C : Fin s → MarkerChart seg}
    {r M h ε L : ℝ}
open Route

def Link (c : MarkerChart seg) (d D : ℕ) (r h ε : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ z : Fin (D+1) → ℝ, ‖z‖ ≤ r ∧ (∀ j, d < j.val → |z j| ≤ h) ∧
    ∀ t ∈ seg, |applyStep c z (f t) - g t| ≤ ε

theorem idle {c : MarkerChart seg} {f : ℝ → ℝ}
    (loc : MapsTo f seg seg) (hr : 0 ≤ r) (hh : 0 ≤ h) (he : 0 ≤ ε) :
    Link c d D r h ε f f := by
  refine ⟨0,by simpa using hr,fun _ _ => by simpa using hh,?_⟩
  intro t ht
  simpa only [applyStep,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,
    c.left (loc ht),sub_self,abs_zero] using he

variable {X J : Type*} {A : X → ℝ → ℝ} {e : ℕ → X → X → Prop}
    {u v : ℕ → X}

theorem pack (hr : 0 ≤ r)
    (edge : ∀ i : Fin s, ∀ x y, e i x y → Link (C i) d D r h ε (A x) (A y))
    (path : Walk e s u) :
    ∃ p : Coeff s D, ‖p‖ ≤ r ∧ High d p h ∧
      ∀ t ∈ seg, Follows C p (fun j => A (u j) t) ε := by
  choose z small high good using fun i : Fin s => edge i _ _ (path i i.isLt)
  let p : Coeff s D := fun w => z w.1 w.2
  refine ⟨p,?_,fun w hw => high _ _ hw,fun t ht i => ?_⟩
  · exact (pi_norm_le_iff_of_nonneg hr).mpr fun w =>
      (norm_le_pi_norm (z w.1) w.2).trans (small _)
  rw [move_eq]
  exact good i t ht

theorem observe_walk (step : ∀ i, Regular (move C D i) 0 r M)
    (big : 1 ≤ M) (nn : 0 ≤ ε) (room : growth M s * ε ≤ r)
    (error : growth M s * ε ≤ h^(2^n))
    (loc : ∀ x, MapsTo (A x) seg seg)
    {p q : Coeff s D} (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r)
    (run : ∀ t ∈ seg, Follows C p (fun j => A (u j) t) ε)
    (run' : ∀ t ∈ seg, Follows C q (fun j => A (v j) t) ε)
    (start : u 0 = v 0) (finish : u s = v s) :
    ∀ x ∈ A (u 0) '' seg, |flow C D s (x,q) - flow C D s (x,p)| ≤ 2*h^(2^n) := by
  rintro _ ⟨t,ht,rfl⟩
  have a := (shadow step big nn room hp (fun _ _ => loc _ ht) (run t ht) le_rfl).trans error
  have b := (shadow step big nn room hq (fun _ _ => loc _ ht) (run' t ht) le_rfl).trans error
  rw [←start,←finish] at b
  rw [abs_sub_comm] at a
  rw [two_mul]
  exact (abs_sub_le _ (A (u s) t) _).trans (add_le_add b a)

end CutOverlaps.History.Recovery
