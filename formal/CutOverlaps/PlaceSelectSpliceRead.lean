import CutOverlaps.PlaceSelectSpliceInformation

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}

namespace Layout

variable (s : Layout W a q μ l L)

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

open Cells Defect

variable {Q : Packet} {J t : ℕ} {θ ζ C width η error H c : ℝ}
    {U B : Cells (Path q.R)}

def read (t : ℕ) (U B : Cells (Path q.R)) (width η error : ℝ) (j : ℕ) :=
  let h := Defect.resolution n j
  reading q.paths (CutOverlaps.words q.R 1) (symbol s.target) (s.tag t) U B
    (s.tag (depth (h/8))) (s.tag (depth (2*h))) (q.gate p (h/2)) width η error

def first (n : ℕ) := Defect.resolution n 0

theorem first_le (n j : ℕ) : first n ≤ Defect.resolution n j := by
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.zero_le j) 1)

structure Evidence (p : Normal F K D I V i r) (s : Layout W a q μ l L)
    (Q : Packet) (m J t : ℕ) (U B : Cells (Path q.R)) (θ width η error : ℝ) : Prop where
  early : t ≤ depth (first n / 8)
  extras : (symbol s.key).refines (U.pair B)
  free : Cells.Separate q.paths U B
  err : 0 ≤ error
  wide : η * width ≤ θ * n
  new : ((dimH K).toReal - η) * width ≤ Cells.entropy q.paths univ U (blank _)
  old : m * Q.information ≤ Cells.entropy q.paths univ B (blank _) + error
  posterior : Cells.entropy q.paths univ (PacketGain.base (s.tag t) U B) (q.gate p (first n/2)) ≤
      3 * θ * n + error
  middle : ∀ j < J, let h := Defect.resolution n j
    (1-θ) * Cells.entropy q.paths univ (s.tag (depth (h/8))) (s.tag t) ≤
      cmi q.paths (symbol s.target) ((PacketGain.base (s.tag t) U B).pair (q.gate p (h/2))) (s.tag t) + error

theorem local_read {j : ℕ} (total : ∑ x, μ x = 1) (slots : 0 < l)
    (baseInfo : Evidence p s Q m J t U B θ width η error)
    (cost : q.chi φ ≤ H + m * Q.lyapunov + width + 7 * θ * n * c + error)
    (hj : j < J) :
    LocalTests (s.read p t U B width η error j) Q (q.data p l slots)
      n m (dimH K).toReal H c θ θ θ := by
  have le := first_le n j
  have mid := s.nested (baseInfo.early.trans
    (depth_mono (div_le_div_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 8))))
  have high := s.nested (depth_mono (show Defect.resolution n j / 8 ≤ 2 * Defect.resolution n j
    by linarith only [Defect.resolution_nonneg n j]))
  have low := q.nested p (depth_mono
    (div_le_div_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 2)))
  have posterior := (Cells.entropy_mono _ MeasurableSet.univ _ low).trans baseInfo.posterior
  exact local_tests q.paths (symbol_known s.target) ((symbol_known s.key).trans baseInfo.extras)
    (s.from_target t) mid high (s.template_free total baseInfo.extras) baseInfo.free baseInfo.err
    baseInfo.wide baseInfo.new baseInfo.old posterior (baseInfo.middle j hj) (q.track_le p _) cost

end Layout
end Shield

end CutOverlaps.History.Sets
