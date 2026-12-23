import CutOverlaps.HistoryScanTier

/-! A bound for two coordinates at each node gives a
uniform bound on the two entire words and their difference. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

theorem Accurate.compare (acc : Accurate φ I z B (t*n) w)
    (size : ∀ a, n ≤ (q.word a).length) (le : v ≤ w)
    (same : y ∈ (start q φ k t j).atPoint x)
    (val : ∀ a, |samples q φ (k+t) z x a - samples q φ (k+t) z y a| ≤ period v) :
    Frame.Close φ I (stem q (k+t) x) (stem q (k+t) y) B (period v) := by
  have sx := common q φ ((start q φ k t j).mem x)
  have sy := common q φ same
  have obs (u) : dist (W (stem q (k+t) y) (z u)) (W (stem q (k+t) x) (z u)) ≤ 2*period v := by
    rw [dist_comm]
    apply plane_close
    intro a
    rw [←at_slot,←at_slot]
    exact val _
  have bound := acc (stem q k x) (stem q k y) (stem q t (shift k x))
    (row_long q size _) v le (by intro u; rw [←sx,←sy]; exact obs u)
  simpa only [Frame.Close,Frame.difference,sx,sy] using bound

theorem Accurate.same (acc : Accurate φ I z B (t*n) w)
    (size : ∀ a, n ≤ (q.word a).length) (le : v ≤ w)
    (same : y ∈ (tier q φ k t j z v).atPoint x) :
    Frame.Close φ I (stem q (k+t) x) (stem q (k+t) y) B (period v) :=
  acc.compare size le same.1 ((inspected q φ _ _ _ _ _).range same)

theorem terminal [Fintype A] (p : Normal F K D I V i r)
    (size : ∀ a, n ≤ (q.word a).length) (acc : Accurate φ I z B (t*n) w)
    (vw : v ≤ w) (cap : B*period v ≤ period L)
    {u : ℕ} {budget : ℝ}
    (price : entropy q.paths univ (tier q φ k t j z v) (blank _) ≤ pointPrice q p u + budget) :
    Efficient q p (k+t) L u budget := by
  obtain ⟨f,read,cost⟩ := Clock.numbered (records q) _ (tier_known q φ k t j z v)
  refine ⟨f,?_,cost.le.trans price⟩
  intro c d h r' hr
  have bound := ((acc.same size vw (read c d h)).1 r' hr).trans cap
  have ext (w : Word q.R (k+t)) : stem q (k+t) (MobiusOverlaps.Cuts.extend w) = q.row w :=
    congrArg q.row (read_extend w)
  rw [←ext c,←ext d]
  exact bound

end CutOverlaps.History.Sets.Scan
