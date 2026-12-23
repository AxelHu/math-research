import CutOverlaps.ClockPacketRenewMean

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
open scoped Classical
variable {K : Set unitInterval} (q : Source K) {l m L : ℕ}

def view (l m L : ℕ) :=
  (location q.model L).pair (Grid.moved (words q.A m) l)

def readout (l L : ℕ) (h : Word q.A m → ℤ → ℝ) (x : Path q.A) :=
  h (block 0 m (shift l x)) (digit L 0 (q.output x))

theorem readout_known (l L : ℕ) (h : Word q.A m → ℤ → ℝ) :
    (view q l m L).Known (readout q l L h) := by
  intro x y hy
  have a : block 0 m (shift l y) = block 0 m (shift l x) := hy.2
  have b : digit L 0 (q.output y) = digit L 0 (q.output x) :=
    (location_at q.model L x y).mp hy.1
  unfold readout
  rw [a,b]

theorem section_int (l : ℕ) {g : Path q.A → ℝ}
    (mg : Measurable g) (unit : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (x : Path q.A) : Integrable (fun y => g (renew q l (y,x))) q.paths := by
  refine Integrable.of_bound (mg.comp ((renew_law q l).measurable.comp
    (measurable_id.prodMk measurable_const))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => ?_)
  change ‖g (renew q l (y,x))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (unit _).1]
  exact (unit _).2

open Pressure.Interval History.Cylinder
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {q}

theorem path_eval (r : Original G q) (l : ℕ) (x : Path q.A) {a : ℝ}
    (ha : a ∈ Line.segment) : composeMaps q.f l x a = line (r.path l x) a := by
  rw [line_apply _ ha]
  exact r.path_action l x ⟨a,ha⟩

theorem row_eval (r : Original G q) (l : ℕ) (x : Path q.A) {a : ℝ}
    (ha : a ∈ Line.segment) : composeMaps q.f l x a = line (r.row (block 0 l x)) a := by
  have e := maps_agree q.f l (x := MobiusOverlaps.Cuts.extend (block 0 l x))
    (y := x) (read_extend _)
  rw [← e,path_eval r l _ ha]
  rfl

theorem read_twice (r : Original G q) (l L : ℕ) (h : Word q.A m → ℤ → ℝ)
    (x y z : Path q.A) :
    readout q l L h (renew q l (renew q m (z,y),x)) =
      h (block 0 m y) (digit L 0 (shifted (r.path l x) r (block 0 m y) (q.output z))) := by
  rw [readout,renew_next,renew_word,renew_point,path_eval r l _ (q.output_in _),
    renew_point,row_eval r m _ (q.output_in _),shifted,line_join _ _ (q.output_in _)]

end DistinctPressure.PacketGain.Clock
