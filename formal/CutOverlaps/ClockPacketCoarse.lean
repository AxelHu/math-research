import CutOverlaps.ClockPacketExpected

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components Decision

variable {K : Set unitInterval} (q : Source K)

def leftPoint (l : ℕ) (x : Path q.A) := composeMaps q.f l x 0

theorem left_in (l : ℕ) (x : Path q.A) : leftPoint q l x ∈ Line.segment :=
  compose_invariant q.sys.forward l x Line.origin

theorem point_index (l k : ℕ) : Indexing (words q.A l)
    (fun x => digit k 0 (leftPoint q l x)) := by
  intro x y h
  exact congrArg (fun g : ℝ → ℝ => digit k 0 (g 0)) (maps_agree q.f l (x := y) (y := x) h)

def address (l k : ℕ) := Signal.recording (point_index q l k)

theorem address_at (l k : ℕ) (x y : Path q.A) :
    y ∈ (address q l k).atPoint x ↔
      digit k 0 (leftPoint q l y) = digit k 0 (leftPoint q l x) := Iff.rfl

theorem prefix_price (k m : ℕ) :
    entropy q.paths univ (Grid.moved (words q.A m) k) (blank _) =
      m * price q.ν id := by
  rw [moved_price,← listing_id,listing_price]

def start (k m v : ℕ) := (address q (k+m) v).pair (Grid.moved (words q.A m) k)

theorem start_known (k m v : ℕ) : (words q.A (k+m)).refines (start q k m v) := by
  refine (Signal.records (point_index q _ _)).pair ?_
  rw [Chunk.join_words]
  exact snd _ _

theorem start_suffix (k m v : ℕ) {x y : Path q.A} (h : y ∈ (start q k m v).atPoint x) :
    block 0 m (shift k y) = block 0 m (shift k x) := h.2

theorem fourfold (k : ℕ) : period k = 4 * period (k+2) := by
  rw [Phase.finer,Phase.finer (k+1)]
  ring

variable {q} {l a b : ℕ} {T : Set (Path q.A)} (B : Band q l a b T)
include B

theorem Band.left_close (x : Path q.A) (hx : x ∈ T) :
    |leftPoint q l x - q.output x| ≤ period a := by
  rw [←Real.dist_eq,q.unroll l x]
  exact (B.upper x hx _ Line.origin _ (q.output_in _)).trans
    (mul_le_of_le_one_right (period_pos _).le (span _ _ Line.origin (q.output_in _)))

theorem Band.left_right (k : ℕ) (slack : k+2 ≤ a) {v : ℕ} (high : k ≤ v) :
    entropy q.paths univ (address q l k) (location q.model v) ≤ three +
      (1 + q.paths.real Tᶜ * (k+1)) + 2 := by
  have small : period a ≤ period (k+2) := tolerance_anti (by exact_mod_cast slack)
  have price := Shared.signal q.paths (address q l k) (location q.model v) (location q.model (k+2))
  have fine := entropy_mono q.paths MeasurableSet.univ (address q l k)
    (snd (location q.model v) (location q.model (k+2)))
  have c : entropy q.paths univ (address q l k) (location q.model (k+2)) ≤ three +
      (1 + q.paths.real Tᶜ * (k+1)) := by
    apply grid_cost q.paths B.meas _ (left_in q l) (address_at q l k)
    intro x hx y hy hit
    have near : |q.output x - q.output y| ≤ period (k+2) :=
      Phase.close ((location_at q.model _ _ _).mp hit).symm
    rw [fourfold k]
    obtain ⟨u,h⟩ := abs_le.mp (B.left_close x hx)
    obtain ⟨s,t⟩ := abs_le.mp (B.left_close y hy)
    obtain ⟨p,r⟩ := abs_le.mp near
    exact abs_le.mpr ⟨by linarith [period_pos (k+2)],by linarith [period_pos (k+2)]⟩
  rcases le_total v (k+2) with le|le
  · have budget := grid_difference q le
    have diff : ((k+2-v:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show k+2-v ≤ 2 by omega)
    linarith only [c,price,fine,budget,diff]
  exact (entropy_mono q.paths MeasurableSet.univ _ (location_refines q.model le)).trans
    (c.trans (le_add_of_nonneg_right (by norm_num)))

end DistinctPressure.PacketGain.Clock
