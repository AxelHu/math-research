import CutOverlaps.PlaceSelectMeshPoint
import CutOverlaps.GridPoint
import CutOverlaps.EntropyProfile

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack

variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

open Cells DistinctPressure.PacketGain

abbrev code := (q.model p).observation.coding

def offset := Classical.choose ((q.code p).phase q.paths)

def location (v : ℕ) := (q.code p).cell (q.offset p) v

def singleInfo (Y : Cells (Path q.R)) := cmi q.paths (CutOverlaps.words q.R 1) Y (blank _)

def info (v : ℕ) := q.singleInfo (q.location p v)

abbrev seen := (q.model p).observation.observed (q.model p).observation.on_core

def limit := (q.seen p).pointInfo (Line.bernoulli q.ν) 1

theorem rare {t : ℝ} (large : 2 ≤ t) :
    q.paths.real (edge (q.code p).value (depth t) (q.offset p) (radius (depth t))) ≤
      2 / (depth t : ℝ) := by
  have h := Classical.choose_spec ((q.code p).phase q.paths)
  simpa only [depth,Fintype.card_bool,Nat.cast_ofNat,offset] using
    h ⌈t⌉₊ (by exact_mod_cast large.trans (Nat.le_ceil t))

theorem coords (w : Path q.R) (j : Bool) :
    (q.code p).value w j = cond j (q.point φ w).im (q.point φ w).re := by
  rw [q.value p]
  cases j <;> rfl

theorem grid {v : ℕ} {w u : Path q.R} :
    u ∈ (q.location p v).atPoint w ↔
      digit v (q.offset p) (q.point φ u).re = digit v (q.offset p) (q.point φ w).re ∧
      digit v (q.offset p) (q.point φ u).im = digit v (q.offset p) (q.point φ w).im := by
  rw [location,Coding.cell_iff]
  simp only [q.coords p,Bool.forall_bool,cond_false,cond_true]

theorem ahead (v : ℕ) : Ahead (q.location p v) := by
  intro x y eq
  rw [location,Coding.cell_iff,(q.code p).future x y eq]
  exact fun _ => rfl

theorem nested {j k : ℕ} (le : j ≤ k) : (q.location p k).refines (q.location p j) :=
  ((q.code p).scales _).nested le

theorem mono : Monotone (q.info p) := by
  intro j k h
  unfold info singleInfo
  rw [split_info q.paths (q.nested p h)]
  exact le_add_of_nonneg_right (cmi_nonneg _ _ _ _)

theorem bounded (v : ℕ) : q.info p v ≤ q.limit p := by
  obtain ⟨Y,hy⟩ := (q.model p).observation.grid_reading (q.model p).observation.on_core
    (q.offset p) v
  have e : trivialCells q.R = blank _ := Cells.ext (fun z => (blank_at z).symm)
  rw [info,singleInfo,cmi,pair_unit,limit,CutOverlaps.Observation.pointInfo,entropyOf,e]
  apply sub_le_sub_left
  rw [location,show (q.code p).cell (q.offset p) v = (q.seen p).read Y from hy.symm]
  exact (q.seen p).alone_read (Line.bernoulli q.ν) _ Y

theorem projected : q.limit p = (q.model p).observation.projectionEntropy (Line.bernoulli q.ν) := by
  let s := (q.model p).observation
  have e := s.info_eq s.on_core (Presentation.injective_inner (q.model p).system)
    (Line.bernoulli q.ν) 1
  rw [tail_zero q.ν _ (s.reads_future s.on_core),add_zero,Nat.cast_one,one_mul] at e
  exact e

end Pack

end CutOverlaps.History.Sets
