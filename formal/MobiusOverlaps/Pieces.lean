import MobiusOverlaps.Euclidean
import MobiusOverlaps.Partition
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Explicit covers in the Euclidean metric. The actual compact
invariant set is covered by two to the n cylinders, each of
diameter at most twice the n-th power of one ninth. -/

noncomputable section
open Set Metric
namespace MobiusOverlaps.Example

def compactSet := chart '' attractor

def piece (n : ℕ) (u : Bits n) := transform (representative u) '' compactSet

theorem prefix_exists (n : ℕ) {x : Point} (hx : x ∈ attractor) :
    ∃ w : List Letter, w.length = n ∧ ∃ y ∈ attractor, run w y = x := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,x,hx,rfl⟩
  | succ n ih =>
    obtain ⟨a,z,hz,rfl⟩ := backward hx
    obtain ⟨w,hw,y,hy,rfl⟩ := ih hz
    exact ⟨a::w,by simp [hw],y,hy,rfl⟩

theorem piece_cover (n : ℕ) : compactSet ⊆ ⋃ u : Bits n, piece n u := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨w,hw,y,hy,rfl⟩ := prefix_exists n hx
  obtain ⟨z,rfl⟩ := all_spellings w hw
  refine mem_iUnion.mpr ⟨z.1, _, mem_image_of_mem chart hy, ?_⟩
  rw [transform,chart.symm_apply_apply,run_attractor _ hy,run_attractor _ hy,
    representative,digits_of,digits_of]

theorem compactSet_unit : compactSet ⊆ closedBall (0:Space) 1 := by
  rintro _ ⟨x,hx,rfl⟩
  exact chart_ball.mpr (in_unit hx)

theorem piece_dist (n : ℕ) (u : Bits n) {x y : Space} (hx : x ∈ piece n u)
    (hy : y ∈ piece n u) : dist x y ≤ (1/9 : ℝ)^n * 2 := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  have a := compactSet_unit hz
  have b := compactSet_unit ht
  refine (contraction _ a b).trans ?_
  rw [representative,encode_length]
  have h := dist_triangle z 0 t
  rw [dist_comm (0:Space) t] at h
  exact mul_le_mul_of_nonneg_left
    (by linarith [mem_closedBall.mp a,mem_closedBall.mp b]) (by positivity)

theorem piece_diam (n : ℕ) (u : Bits n) :
    ediam (piece n u) ≤ ENNReal.ofReal ((1/9 : ℝ)^n * 2) := by
  refine ediam_le fun _ hx _ hy => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (piece_dist n u hx hy)

end MobiusOverlaps.Example
