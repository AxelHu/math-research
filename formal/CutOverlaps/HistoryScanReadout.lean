import CutOverlaps.HistoryScanFocus

/-! A readout sees only the final grid square and the fresh
finite block of records. Its mean is calculated by two
successive renewals of an independent tail. -/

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

def stem (l : ℕ) (x : Path q.R) := q.row (block 0 l x)

def view (l m L : ℕ) :=
  (q.location p L).pair (Grid.moved (CutOverlaps.words q.R m) l)

def readout (l L : ℕ) (h : Word q.R m → GridPoint → ℝ) (x : Path q.R) :=
  h (block 0 m (shift l x)) (idx q p L x)

theorem readout_known (l L : ℕ) (h : Word q.R m → GridPoint → ℝ) :
    (view q p l m L).Known (readout q p l L h) := by
  intro x y hy
  have a : block 0 m (shift l y) = block 0 m (shift l x) := hy.2
  have b : idx q p L y = idx q p L x := (sample_grid q p L x y).mp hy.1
  unfold readout
  rw [a,b]

include p
theorem renew_point (l : ℕ) (y x : Path q.R) :
    q.point φ (renew (records q) l (y,x)) = W (stem q l x) (q.point φ y) := by
  have eq : q.point φ (shift l (renew (records q) l (y,x))) = q.point φ y := by
    rw [q.value p,q.value p]
    apply tendsto_nhds_unique (q.tends p _)
    refine (q.tends p y).congr' (Eventually.of_forall fun j => ?_)
    exact congrFun (maps_agree (q.map φ) j (Clock.renew_next (records q) l j y x)).symm _
  have same : block (A := q.R) 0 l (renew (records q) l (y,x)) = block 0 l x :=
    Clock.renew_word (records q) l y x
  rw [← q.split p l,eq,same]
  rfl

theorem read_twice (l L : ℕ) (h : Word q.R m → GridPoint → ℝ)
    (x y z : Path q.R) :
    readout q p l L h (renew (records q) l (renew (records q) m (z,y),x)) =
      h (block 0 m y) (pairDigit L
        (W (stem q l x ++ q.row (block 0 m y)) (q.point φ z) + offset q p)) := by
  have same : block (A := q.R) 0 m
      (shift l (renew (records q) l (renew (records q) m (z,y),x))) = block 0 m y :=
    (renew_next (records q) l m (renew (records q) m (z,y)) x).trans (renew_word (records q) m z y)
  rw [readout,same,idx,shifted,renew_point q p,renew_point q p,
    RealMultipliers.word_append]
  rfl

end CutOverlaps.History.Sets.Scan
