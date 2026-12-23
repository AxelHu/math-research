import CutOverlaps.HistoryScanReadout

/-! The separator on each possible fresh block is chosen
independently. On the other blocks it is the zero function. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Step.Plane
open Clock (renew renew_next renew_word renew_law renewal section_int)
variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)
    {L : ℕ} {e γ β : ℝ} {P Q : List A}

local notation "W" => RealMultipliers.word φ

def detector (P Q : List A) (L : ℕ) (e γ : ℝ)
    (h : Word q.R m → GridPoint → ℝ) (w : Word q.R m) :=
  ∃ R : Path q.R → ℝ, (∀ j, h w j ∈ Icc 0 1) ∧ Integrable R q.paths ∧
    (successful q φ (offset q p) m L e γ P Q).indicator (fun _ => γ) w ≤
      (∫ x, R x ∂q.paths) ∧
    ∀ x, ∀ y z : ℂ, dist y (W (P ++ q.row w) (q.point φ x)) ≤ e →
      dist z (W (Q ++ q.row w) (q.point φ x)) ≤ e →
      R x ≤ h w (pairDigit L (z+offset q p)) - h w (pairDigit L (y+offset q p))

theorem detectors (P Q : List A) (m L : ℕ) (e γ : ℝ) :
    ∃ h : Word q.R m → GridPoint → ℝ, ∀ w, detector q p P Q L e γ h w := by
  let T := successful q φ (offset q p) m L e γ P Q
  have one (w : Word q.R m) : ∃ f : GridPoint → ℝ, detector q p P Q L e γ (fun _ => f) w := by
    by_cases hw : w ∈ T
    · obtain ⟨f,R,good,it,mean,obs⟩ := show Walk.Responds q.paths _ _ _ _ _ _ _ from hw
      refine ⟨f,R,good,it,?_,obs⟩
      rwa [Set.indicator_of_mem hw]
    refine ⟨fun _ => 0,fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,integrable_const _,?_,?_⟩
    · rw [Set.indicator_of_notMem hw,integral_zero]
    intros
    exact (sub_zero _).ge
  choose h ok using one
  exact ⟨h,ok⟩

def closeTo (l : ℕ) (P : List A) (e : ℝ) (x : Path q.R) :=
  ∀ y ∈ I, dist (W (stem q l x) y) (W P y) ≤ e

variable {q}

include p in
theorem closeTo.append {x : Path q.R} (hit : closeTo q (φ := φ) (I := I) l P e x)
    (w : Word q.R m) (y : Path q.R) :
    dist (W (stem q l x ++ q.row w) (q.point φ y)) (W (P ++ q.row w) (q.point φ y)) ≤ e := by
  rw [RealMultipliers.word_append, RealMultipliers.word_append]
  exact hit _ (interior_subset (p.sub (p.core.stable _ (q.mem p y))))

end CutOverlaps.History.Sets.Scan
