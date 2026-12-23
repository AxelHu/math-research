import CutOverlaps.HistoryCircleWalk
import CutOverlaps.HistoryCircleJets

/-! Two walks with the same endpoints visit the same labels.
Each actual starting map supplies a complex disk for Cauchy recovery. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Circle
open Direct

variable {I : Set ℂ} {s d D k n : ℕ} {C : Fin s → MarkerChart I}
    {r M h ε L : ℝ}

open Recovery (growth growth_mono growth_big)
open Route

variable {X J : Type*} {A : X → ℂ → ℂ} {e : ℕ → X → X → Prop}

def Wide (I : Set ℂ) (A : X → ℂ → ℂ) (w : ℝ) : Prop :=
  ∀ x, ∃ a, closedBall a w ⊆ A x '' I

theorem endpoints (hd : d ≤ D) (id : Detects C d n L)
    (reg : Regular I (flow C D s) (n+1) r M) (lt : r < L)
    (step : ∀ i, Regular I (move C D i) 0 r M)
    {w : ℝ} (pos : 0 < h) (pw : 0 < w) (unit : w ≤ 1) (room : growth M s * ε ≤ r)
    (nn : 0 ≤ ε) (error : growth M s * ε ≤ h*w^n)
    (loc : ∀ x, MapsTo (A x) I I) (wide : Wide I A w)
    (R : X → J) (stable : ∀ x y, (∀ t ∈ I,
      ‖A x t - A y t‖ ≤ growth M s * (ε + loss n M L * h)) → R x = R y)
    (edge : ∀ i : Fin s, ∀ x y, e i x y → Link (C i) d D r h ε (A x) (A y)) :
    Endpoints e R s := by
  intro u v left right start finish k hk
  obtain ⟨p,hp,a,run⟩ := pack reg.pos.le edge left
  obtain ⟨q,hq,b,run'⟩ := pack reg.pos.le edge right
  obtain ⟨z,inside⟩ := wide (u 0)
  have mid := observe_walk step reg.large nn room loc hp hq run run' start finish
  have value := identify hd id reg lt hp hq pos pw unit
    (inside.trans ((loc _).image_subset)) (fun _ ht => (mid _ (inside ht)).trans (mul_le_mul_of_nonneg_left error (by norm_num))) a b
  apply stable
  intro t ht
  have e := compare step reg.large nn hp hq (fun _ _ => loc _ ht)
    (fun _ _ => loc _ ht) (run t ht) (run' t ht) (by rw [start]) hk
  rw [norm_sub_rev] at value
  exact e.trans (mul_le_mul (growth_mono reg.large hk) (add_le_add le_rfl value)
    (by positivity) (zero_le_one.trans (growth_big reg.large _)))

theorem common (compact : IsCompact I) (id : Detects C d n L) (D : ℕ) :
    ∃ r M : ℝ, r < L ∧ Regular I (flow C D s) (n+1) r M ∧
      ∀ i, Regular I (move C D i) 0 r M := by
  obtain ⟨r,M,main⟩ := regular compact (n+1)
    (show ∀ x ∈ I, AnalyticAt ℂ (flow C D s) (x,0) from
      fun _ hx => markerProduct_analytic _ _ _ hx)
  obtain ⟨u,V,pos,_,each⟩ :=
    simultaneous compact (move C D) 0 (fun i _ hx => markerProduct_analytic _ _ _ hx)
  have good := lt_min (lt_min main.pos pos) (half_pos id.1)
  refine ⟨min (min r u) (L/2),max M V,
    (min_le_right _ _).trans_lt (half_lt_self id.1),?_,?_⟩
  · exact main.smaller good ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _)
  exact fun i => (each i).smaller good ((min_le_left _ _).trans (min_le_right _ _))
    (le_max_right _ _)


end CutOverlaps.History.Circle
