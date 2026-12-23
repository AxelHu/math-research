import CutOverlaps.HistoryScanAccurate
import CutOverlaps.HistoryScanGap

/-! A tier records two real digits per marked node. -/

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

open Decision
variable (q : Pack A) (φ : A → ℂ → ℂ)

def slot (d : ℕ) : Fin (2*d) ≃ Fin 2 × Fin d :=
  Fintype.equivOfCardEq (by simp)

def samples (l : ℕ) (z : Fin d → ℂ) (x : Path q.R) (j : Fin (2*d)) :=
  plane (RealMultipliers.word φ (stem q l x) (z (slot d j).2)) (slot d j).1

theorem at_slot (l : ℕ) (z : Fin d → ℂ) (x : Path q.R) (a : Fin 2) (j : Fin d) :
    samples q φ l z x ((slot d).symm (a,j)) =
      plane (RealMultipliers.word φ (stem q l x) (z j)) a := by
  simp only [samples,Equiv.apply_symm_apply]

theorem sample_index (l : ℕ) (z : Fin d → ℂ) (v : ℕ) :
    Indexing (CutOverlaps.words q.R l) (fun x j => digit v 0 (samples q φ l z x j)) := by
  intro x y h
  funext a
  simp only [samples,stem,show block 0 l y = block 0 l x from h]

def tier (k t j : ℕ) (z : Fin d → ℂ) (v : ℕ) :=
  (start q φ k t j).pair (Signal.recording (sample_index q φ (k+t) z v))

theorem tier_known (k t j : ℕ) (z : Fin d → ℂ) (v : ℕ) :
    (CutOverlaps.words q.R (k+t)).refines (tier q φ k t j z v) :=
  (start_known q φ _ _ _).pair (Signal.records (sample_index _ _ _ _ _))

theorem inspected (k t j : ℕ) (z : Fin d → ℂ) (v : ℕ) :
    Clock.Inspect (start q φ k t j) (tier q φ k t j z v) (samples q φ (k+t) z) v := by
  intro x y
  constructor
  · intro h
    exact ⟨h.1,fun a => congrFun (show (fun i => digit v 0 (samples q φ (k+t) z y i)) =
      (fun i => digit v 0 (samples q φ (k+t) z x i)) from h.2) a⟩
  exact fun h => ⟨h.1,funext h.2⟩

theorem row_long (long : ∀ a, n ≤ (q.word a).length) (v : Word q.R t) :
    t*n ≤ (q.row v).length := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Pack.row,List.ofFn_succ,List.flatten_cons,List.length_append,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (long _) (ih _)

theorem common {x y : Path q.R} (same : y ∈ (start q φ k t j).atPoint x) :
    RealMultipliers.word φ (stem q (k+t) y) =
      RealMultipliers.word φ (stem q k y ++ stem q t (shift k x)) := by
  rw [RealMultipliers.word_append,stem,stem,stem,q.row_path,q.row_path,q.row_path,
    compose_add,maps_agree (q.map φ) t (start_suffix q φ _ _ _ same)]

end CutOverlaps.History.Sets.Scan
