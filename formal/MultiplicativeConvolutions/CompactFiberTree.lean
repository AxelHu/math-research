import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! A constructive (least-index) measurable branch through every nonempty
fiber of a compact joint relation. All tests are projections of closed
subsets of the original compact relation. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactFiberTree
open Set Filter MeasureTheory Topology
open scoped Classical
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MetricSpace Y]

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _=>trivial⟩

def cell (y : ℕ→Y) (r : ℕ→ℝ) : List ℕ→Set Y
  | [] => univ
  | j::w => cell y r w ∩ Metric.closedBall (y j) (r w.length)

theorem closed_cell (y : ℕ→Y) (r : ℕ→ℝ) (w : List ℕ) : IsClosed (cell y r w) := by
  induction w with
  | nil => exact isClosed_univ
  | cons j w ih => exact ih.inter Metric.isClosed_closedBall

def hit (L : Set (X×Y)) (y : ℕ→Y) (r : ℕ→ℝ) (w : List ℕ) : Set X :=
  Prod.fst '' (L ∩ Prod.snd ⁻¹' cell y r w)

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem mem_hit (L : Set (X×Y)) (y : ℕ→Y) (r : ℕ→ℝ) (w : List ℕ) (x : X) :
    x∈hit L y r w ↔ ∃ b : Y,(x,b)∈L ∧ b∈cell y r w := by
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨(x,b),h,rfl⟩

theorem hit_measurable (L : Set (X×Y)) (hL : IsCompact L) (y : ℕ→Y) (r : ℕ→ℝ) (w : List ℕ) :
    MeasurableSet (hit L y r w) :=
  (((hL.inter_right ((closed_cell y r w).preimage continuous_snd)).image continuous_fst).isClosed).measurableSet

def eligible (L : Set (X×Y)) (y : ℕ→Y) (r : ℕ→ℝ) (w : List ℕ) (x : X) (j : ℕ) : Prop :=
  x∈hit L y r (j::w) ∨ j=0 ∧ x∉⋃ i,hit L y r (i::w)

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem eligible_exists (L : Set (X×Y)) (y : ℕ→Y) (r : ℕ→ℝ) (w : List ℕ) (x : X) :
    ∃ j,eligible L y r w x j := by
  by_cases h : ∃ j,x∈hit L y r (j::w)
  · obtain ⟨j,h⟩ := h;exact ⟨j,Or.inl h⟩
  · exact ⟨0,Or.inr ⟨rfl,fun hx=>h (mem_iUnion.mp hx)⟩⟩

def next (L : Set (X×Y)) (y : ℕ→Y) (r : ℕ→ℝ) (w : List ℕ) (x : X) : ℕ :=
  Nat.find (eligible_exists L y r w x)

theorem measurable_next (L : Set (X×Y)) (hL : IsCompact L) (y : ℕ→Y) (r : ℕ→ℝ) (w : List ℕ) :
    Measurable (next L y r w) := by
  apply measurable_find
  intro j
  by_cases hj : j=0
  · simpa only [eligible,hj,true_and] using
      (hit_measurable L hL y r (0::w)).union ((MeasurableSet.iUnion fun i=>hit_measurable L hL y r (i::w)).compl)
  · simpa only [eligible,hj,false_and,or_false] using hit_measurable L hL y r (j::w)

def path (L : Set (X×Y)) (y : ℕ→Y) (r : ℕ→ℝ) : ℕ→X→List ℕ
  | 0,_ => []
  | n+1,x => next L y r (path L y r n x) x :: path L y r n x

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem path_length (L : Set (X×Y)) (y : ℕ→Y) (r : ℕ→ℝ) (n : ℕ) (x : X) :
    (path L y r n x).length=n := by induction n <;> simp_all [path]

set_option backward.isDefEq.respectTransparency false in
theorem measurable_path (L : Set (X×Y)) (hL : IsCompact L) (y : ℕ→Y) (r : ℕ→ℝ) (n : ℕ) :
    Measurable (path L y r n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hf : Measurable (fun z : (List ℕ)×X=>next L y r z.1 z.2) :=
      measurable_from_prod_countable_right (measurable_next L hL y r)
    have hg : Measurable (fun x=>next L y r (path L y r n x) x) := hf.comp (f:=fun x : X => (path L y r n x,x)) (ih.prodMk measurable_id)
    exact (measurable_of_countable (fun z : ℕ×List ℕ=>z.1::z.2)).comp (hg.prodMk ih)

set_option backward.isDefEq.respectTransparency false in
theorem measurable_index (L : Set (X×Y)) (hL : IsCompact L) (y : ℕ→Y) (r : ℕ→ℝ) (n : ℕ) :
    Measurable (fun x=>next L y r (path L y r n x) x) := by
  have hf : Measurable (fun z : (List ℕ)×X=>next L y r z.1 z.2) :=
    measurable_from_prod_countable_right (measurable_next L hL y r)
  exact hf.comp (f:=fun x : X => (path L y r n x,x)) ((measurable_path L hL y r n).prodMk measurable_id)

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem hit_path (L : Set (X×Y)) (y : ℕ→Y) (hy : DenseRange y) (r : ℕ→ℝ) (hr : ∀ n,0<r n)
    (x : X) (hx : x∈Prod.fst '' L) (n : ℕ) : x∈hit L y r (path L y r n x) := by
  induction n with
  | zero =>
    obtain ⟨⟨a,b⟩,h,rfl⟩ := hx
    exact (mem_hit L y r [] a).mpr ⟨b,h,mem_univ _⟩
  | succ n ih =>
    let w := path L y r n x
    obtain ⟨b,hL,hC⟩ := (mem_hit L y r w x).mp ih
    obtain ⟨j,hj⟩ := hy.exists_dist_lt b (hr w.length)
    have H : x∈hit L y r (j::w) := (mem_hit L y r (j::w) x).mpr ⟨b,hL,hC,hj.le⟩
    have he : eligible L y r w x (next L y r w x) := Nat.find_spec (eligible_exists L y r w x)
    exact he.elim id (fun bad=>False.elim (bad.2 (mem_iUnion.mpr ⟨j,H⟩)))

end MultiplicativeConvolutions.CompactFiberTree
