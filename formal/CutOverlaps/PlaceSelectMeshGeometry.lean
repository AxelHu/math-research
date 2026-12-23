import CutOverlaps.PlaceSelectMeshFringe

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

def Inverse (φ : A → ℂ → ℂ) (I : Set ℂ) (d : ℕ) : Prop :=
  ∀ (j : ℕ) (x : Path q.R) (a b : ℂ), a ∈ I → b ∈ I →
    dist a b ≤ (2:ℝ)^(d*j) *
      dist (composeMaps (q.map φ) j x a) (composeMaps (q.map φ) j x b)

def Uniform (φ : A → ℂ → ℂ) (I : Set ℂ) (P : Cells (Path q.R)) (j : ℕ) (ε : ℝ) : Prop :=
  ∀ x y, y ∈ P.atPoint x → ∀ z ∈ I,
    dist (composeMaps (q.map φ) j x z) (composeMaps (q.map φ) j y z) ≤ ε

theorem inverse {d m : ℕ} (cost : Room p.sys.extension d)
    (short : ∀ j, (q.word j).length ≤ m) : q.Inverse φ I (d*m) := by
  letI : Nonempty A := ⟨i⟩
  intro j x a b ha hb
  let u := q.row (block 0 j x)
  have low := cost.word_lower u.length (MobiusOverlaps.Cuts.extend u.get) ⟨a,p.sys.sub ha⟩ ⟨b,p.sys.sub hb⟩
  change dist a b ≤ (2:ℝ)^(d*u.length) *
    dist (((multiply p.sys.outer u.length (MobiusOverlaps.Cuts.extend u.get)).map ⟨a,p.sys.sub ha⟩):ℂ)
      (((multiply p.sys.outer u.length (MobiusOverlaps.Cuts.extend u.get)).map ⟨b,p.sys.sub hb⟩):ℂ) at low
  rw [History.value_outer,History.value_outer,Shield.path_word] at low
  rw [←q.row_path,mul_assoc]
  exact low.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (q.length short _))) dist_nonneg)

include p

theorem point_mem (x : Path q.R) : q.point φ x ∈ I :=
  interior_subset (p.sub (q.mem p x))

theorem unroll (j : ℕ) (x : Path q.R) :
    q.point φ x = composeMaps (q.map φ) j x (q.point φ (shift j x)) := by
  rw [← q.row_path,q.split p]

theorem weak (j : ℕ) (x : Path q.R) {a b : ℂ} (ha : a ∈ I) (hb : b ∈ I) :
    dist (composeMaps (q.map φ) j x a) (composeMaps (q.map φ) j x b) ≤ dist a b := by
  rw [←q.row_path]
  by_cases eq : a = b
  · simp [eq]
  generalize q.row (block 0 j x) = u
  cases u with
  | nil => exact le_rfl
  | cons z u => exact (strict p _ (by simp) (p.sys.sub ha) (p.sys.sub hb) eq).le

theorem forward_prefix {x y : Path q.R} {j : ℕ}
    (same : y ∈ (CutOverlaps.words q.R j).atPoint x) :
    dist (q.point φ x) (q.point φ y) ≤ dist (q.point φ (shift j x)) (q.point φ (shift j y)) := by
  rw [q.unroll p j x,q.unroll p j y, TestGeometry.maps_agree (q.map φ) j
    (show block 0 j y = block 0 j x from same)]
  exact q.weak p j x (q.point_mem p _) (q.point_mem p _)

theorem reverse_prefix {x y : Path q.R} {j d : ℕ} (inv : q.Inverse φ I d)
    (same : y ∈ (CutOverlaps.words q.R j).atPoint x) :
    dist (q.point φ (shift j x)) (q.point φ (shift j y)) ≤
      (2:ℝ)^(d*j) * dist (q.point φ x) (q.point φ y) := by
  refine (inv j x _ _ (q.point_mem p _) (q.point_mem p _)).trans_eq ?_
  rw [← q.unroll p j x,← TestGeometry.maps_agree (q.map φ) j
    (show block 0 j y = block 0 j x from same),← q.unroll p j y]

end Pack

end CutOverlaps.History.Sets
